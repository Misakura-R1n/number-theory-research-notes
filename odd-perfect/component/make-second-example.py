from pathlib import Path
from math import prod
import json
P=[3,5,17,257,117163,148727];E=[31,21,12,6,2,2]
N=prod(p**e for p,e in zip(P,E));R=prod(P)
X=min(p**(e+1) for p,e in zip(P,E))
def term(p,e):return f'({p}^{e} : ℕ)'
def chain(words):
    if len(words)==1:return words[0]
    return f'({words[0]} * {chain(words[1:])})'
def fact(e):return chain([term(p,a) for p,a in zip(P,e)])
S='{'+', '.join(map(str,P))+'}'
out=['import Construction','import Mathlib.Tactic.NormNum.Prime','','open Finset','namespace PrimitiveComponent.SecondExample','',
     'def N : ℕ := '+fact(E),'private def sig (n : ℕ) := n.divisors.sum id','',
     'private theorem sig_mul {a b : ℕ} (h : a.Coprime b) : sig (a*b) = sig a * sig b := h.sum_divisors_mul',
     'private theorem sig_pow {p : ℕ} (h : p.Prime) (e : ℕ) : sig (p^e) = ∑ j ∈ range (e+1), p^j := Nat.sum_divisors_prime_pow h','']
for p in P:out.append(f'private theorem prime{p} : Nat.Prime {p} := by norm_num1')
out+=['',f'theorem support : N.primeFactors = {S} := by','  unfold N']
terms=[term(p,e) for p,e in zip(P,E)]
for j in range(5):out.append(f'  rw [Nat.primeFactors_mul (by decide : {terms[j]} ≠ 0) (by decide : {chain(terms[j+1:])} ≠ 0)]')
for p,e in zip(P,E):out.append(f'  rw [Nat.primeFactors_pow {p} (by decide : ({e}:ℕ) ≠ 0), prime{p}.primeFactors]')
out+=['  decide','','private theorem factors : N.factorization = '+' + '.join(f'Finsupp.single {p} {e}' for p,e in zip(P,E))+' := by','  unfold N']
for j in range(5):out.append(f'  rw [Nat.factorization_mul (by decide : {terms[j]} ≠ 0) (by decide : {chain(terms[j+1:])} ≠ 0)]')
for p,e in zip(P,E):out.append(f'  rw [prime{p}.factorization_pow]')
out+=['  abel','',f'theorem radical_N : radical N = {R} := by','  rw [radical, support]','  decide','']
for j,g in enumerate([None]+list(range(6))):
    A=E.copy()
    if g is not None:A[g]-=1
    label='full' if g is None else f'div{P[g]}'
    elem='N' if g is None else f'(N / {P[g]})'
    sigma=prod((p**(a+1)-1)//(p-1) for p,a in zip(P,A))
    out += [f'private theorem sigma_{label} : sig {elem} = {sigma} := by']
    if g is None:out.append('  unfold N')
    else:out.append(f'  rw [show N / {P[g]} = {fact(A)} by decide]')
    terms=[term(p,a) for p,a in zip(P,A)]
    for i in range(5):
        out.append(f'  rw [sig_mul (by decide : Nat.Coprime {terms[i]} {chain(terms[i+1:])})]')
    for p,a in zip(P,A):out.append(f'  rw [sig_pow prime{p} {a}]')
    out+=['  decide','']
out+=['theorem nondeficient : 2*N ≤ N.divisors.sum id := by','  change 2*N ≤ sig N','  rw [sigma_full]','  decide','',
      'theorem primitive : isPrimitive N := by','  apply (primitive_iff_prime_deletions N (by decide)).mpr','  intro p hp','  rw [support] at hp',
      '  simp only [Finset.mem_insert, Finset.mem_singleton] at hp','  rcases hp with '+' | '.join('rfl' for _ in P)]
for p in P:
    out+=[f'  · apply (deficient_iff_index _ (by decide : 0 < N / {p})).mp',f'    change sig (N / {p}) < 2*(N / {p})',f'    rw [sigma_div{p}]','    decide']
out+=['',f'theorem all_components (p : ℕ) (hp : p ∈ N.primeFactors) : {X} ≤ p^(N.factorization p+1) := by',
      '  rw [support] at hp','  rw [factors]','  simp only [Finset.mem_insert, Finset.mem_singleton] at hp',
      '  rcases hp with '+' | '.join('rfl' for _ in P)+' <;> norm_num [Finsupp.single_apply]','',
      f'theorem attained : (117163 : ℕ)^(N.factorization 117163+1) = {X} := by',
      '  rw [factors]','  norm_num [Finsupp.single_apply]','',
      'theorem second_example : N ≠ 4164647056479 ∧ 0 < N ∧ 2*N ≤ N.divisors.sum id ∧ isPrimitive N ∧',
      '    ∀ p ∈ N.primeFactors, radical N < p^(N.factorization p+1) := by',
      '  refine ⟨by decide, by decide, nondeficient, primitive, ?_⟩',
      '  intro p hp','  rw [radical_N]',f'  exact lt_of_lt_of_le (by decide : {R} < {X}) (all_components p hp)','',
      'end PrimitiveComponent.SecondExample']
proof=Path('PrimeDeletions.lean').read_text(encoding='utf-8-sig')
lemmas=proof.split('namespace PrimitiveComponent',1)[1].rsplit('end PrimitiveComponent',1)[0]
out[0]='import Mathlib.NumberTheory.ArithmeticFunction.Misc' + chr(10) + 'import Mathlib.NumberTheory.FactorisationProperties' + chr(10) + 'import Mathlib.Tactic.Abel'
idx=out.index('namespace PrimitiveComponent.SecondExample')+1
out[idx:idx]=['', 'def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p',
   'def isPrimitive (n : ℕ) : Prop := ∀ d : ℕ, d ∣ n → d < n → d.divisors.sum id < 2*d',lemmas]
extra = '''
theorem previous_component (p : ℕ) (hp : p ∈ N.primeFactors) : p^(N.factorization p) < radical N := by
  rw [support] at hp
  rw [factors, radical_N]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Finsupp.single_apply]

theorem unique_on_support {n : ℕ} (hn : 0 < n) (hs : n.primeFactors = N.primeFactors)
    (hpr : isPrimitive n) (hw : ∀ p ∈ n.primeFactors, radical n ≤ p^(n.factorization p+1)) : n = N := by
  have hr : radical n = radical N := by simp only [radical, hs]
  have hdiv : N ∣ n := by
    apply (Nat.factorization_le_iff_dvd (by decide : N ≠ 0) hn.ne').mp
    intro p
    by_cases h : p ∈ N.primeFactors
    · by_contra! hl
      have hpow := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors h).pos
        (show n.factorization p + 1 ≤ N.factorization p by omega)
      have hw' := hw p (hs.symm ▸ h)
      rw [hr] at hw'
      exact (not_lt_of_ge (le_trans hw' hpow)) (previous_component p h)
    · have hz : N.factorization p = 0 := by
        by_contra hne
        exact h (by simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using hne)
      simp [hz]
  by_contra hnneq
  have hlt : N < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv) (Ne.symm hnneq)
  exact (not_lt_of_ge nondeficient) (hpr N hdiv hlt)
'''
out.insert(out.index('end PrimitiveComponent.SecondExample'),extra)
Path('SecondExample.lean').write_text('\n'.join(out)+'\n',encoding='utf-8')


