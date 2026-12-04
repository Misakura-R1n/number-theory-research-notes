from pathlib import Path
import json
import math
import sys
from itertools import combinations

HERE = Path(__file__).resolve().parent
helpers = '''import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Filter.Basic

namespace FiniteTuranCertificate

def rank {n : ℕ} (s : Finset (Fin n)) : ℕ :=
  ∑ x ∈ s, x.val.choose (s.filter fun y => y ≤ x).card

def edges (n bits : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 3).filter fun s => bits.testBit (rank s)

def noTetra (n bits : ℕ) : Bool :=
  decide (∀ q ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
    ∃ e ∈ q.powersetCard 3, bits.testBit (rank e) = false)

theorem uniform {n bits : ℕ} {e : Finset (Fin n)} (h : e ∈ edges n bits) : e.card = 3 :=
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2

theorem tetra_free {n bits : ℕ} (hc : noTetra n bits = true)
    (q : Finset (Fin n)) (hq : q.card = 4) : ¬ q.powersetCard 3 ⊆ edges n bits := by
  have hq' : q ∈ (Finset.univ : Finset (Fin n)).powersetCard 4 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hq⟩
  obtain ⟨e,he,hbit⟩ := of_decide_eq_true hc q hq'
  intro h
  have hp := (Finset.mem_filter.mp (h he)).2
  simp [hbit] at hp

def predicted (n : ℕ) :=
  let a := n/3
  let b := (n+1)/3
  let c := (n+2)/3
  a*b*c + a.choose 2*b + b.choose 2*c + c.choose 2*a

'''
bridge_theorem = '''theorem refutes {n bits : ℕ} (hs : predicted n < (edges n bits).card)
    (hc : noTetra n bits = true) : ¬ Frozen := by
  intro h
  have hle := (h n).2 (show (edges n bits).card ∈ _ from
    ⟨edges n bits, fun _ he => uniform he, tetra_free hc, rfl⟩)
  exact (Nat.not_le_of_lt hs) hle

'''

def encode(n,edges):
    if len(set(edges)) != len(edges):
        raise ValueError('Duplicate edges')
    for a,b,c in edges:
        if not 0 <= a < b < c < n:
            raise ValueError('Every edge must have three ordered vertices in range')
    ranks = [a+math.comb(b,2)+math.comb(c,3) for a,b,c in edges]
    assert len(set(ranks)) == len(edges)
    return sum(1<<j for j in ranks)

def write_control():
    frozen = '(\nopen scoped Classical in\nletI := Classical.propDecidable;\nopen Filter in\n∀ n : ℕ,\n  let a := n/3;\n  let b := (n+1)/3;\n  let c := (n+2)/3;\n  let sizes : Set ℕ := {k | ∃ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card=3) ∧\n    (∀ S : Finset (Fin n), S.card=4 → ¬ S.powersetCard 3 ⊆ E) ∧ E.card=k};\n  IsGreatest sizes (a*b*c + a.choose 2 * b + b.choose 2 * c + c.choose 2 * a)\n)'
    bridge = 'def Frozen : Prop := ' + frozen + '\n\n' + bridge_theorem
    zones=[0]*2+[1]*2+[2]*2
    model=[]
    for edge in combinations(range(len(zones)),3):
        counts=[sum(zones[v]==z for v in edge) for z in range(3)]
        if max(counts)==1 or any(counts[z]==2 and counts[(z+1)%3]==1 for z in range(3)):
            model.append(edge)
    assert len(model) == 14
    bits=encode(len(zones),model)
    (HERE/'FiniteTuranCertificate.lean').write_text(helpers+bridge+
       'end FiniteTuranCertificate\n',encoding='utf8')
    (HERE/'CertificateControls.lean').write_text('import FiniteTuranCertificate\n\n'
       'open FiniteTuranCertificate\n\n'+
       f'def cyclicMask : ℕ := {bits}\n\n'+
       'set_option maxRecDepth 32768 in\nset_option maxHeartbeats 1500000 in\n'
       'theorem control_card : (edges 6 cyclicMask).card = 14 := by decide +kernel\n\n'
       'set_option maxRecDepth 32768 in\nset_option maxHeartbeats 2500000 in\n'
       'theorem control_free : noTetra 6 cyclicMask = true := by decide +kernel\n\n'
       'theorem control_tetra : noTetra 4 15 = false := by decide +kernel\n',encoding='utf8')

if __name__=='__main__':
    write_control()

