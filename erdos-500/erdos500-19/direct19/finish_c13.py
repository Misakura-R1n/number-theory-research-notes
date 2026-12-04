"""Audit the completed search, replay its hardest certificates, and write a private summary."""
from pathlib import Path
import json
from replay13 import audit,replay
from run13 import HERE,ROOT,STAGES

def main():
    checks=audit(True)
    final=[]
    for tag,budget in STAGES:
        stage=ROOT/tag
        if not stage.is_dir():continue
        best=(-1,0,0);hardest=(-1,0,0)
        for f in stage.glob('*.tsv'):
            for line in f.read_text().splitlines():
                row=list(map(int,line.split()))
                if row[3]==0:best=max(best,(row[5],row[0],row[1]))
                else:hardest=max(hardest,(row[5],row[0],row[1]))
        for score,i,T in (best,hardest):
            if score>0:final.append((i,T))
    for i,T in dict.fromkeys(final):replay(i,T)
    checks['replayed_all_stages']=[list(k) for k in dict.fromkeys(final)]
    (ROOT/'independent-audit.json').write_text(json.dumps(checks,indent=2),encoding='ascii')
    stages=[(tag,checks['per_stage'][tag],checks['unresolved'].get(tag,0),checks['nodes'][tag]) for tag in checks['per_stage']]
    body=['# 十七点四百零五边核，共度十三的完整排除','',
          '固定目录中的 1909 个十七点 405 边核。若十九点有 574 边，另两点度均至少 91，且其共同的老邻点恰有 13 个，则每张老点链接有 78 条边，其余四个老点组成补集。先前对十八点 484 至 486 边父图的扩张检查排除了这两个新点中有一个度数至多 90 的情况。','','在核的自同构群下，共 1,475,131 个补集轨道，按重数还原为 4,543,420 个有标号补集。全部轨道都已精确排除，零未决。下面的节点数按处理阶段记，重新运行困难轨道的节点另计。','',
          '| 阶段 | 轨道 | 转入更高预算 | 节点 |','|---|---:|---:|---:|']
    body.extend(f'| {label} | {n:,} | {k:,} | {v:,} |' for label,n,k,v in stages)
    body.extend(['','每个轨道的 tsv 记录带种子、顶点集、轨道重数、结论、节点限额、实际节点、通过初筛的局部状态、着色叶数和遍历摘要。每个种子的收据核对 SHA-256。独立核查逐行核对初始轨道身份、所有未决项向下一阶段的转移、每个阶段结果的摘要及最终全数。每个阶段各选一个最重的已决轨道、一个需要重试的轨道，重新执行保存的二进制，逐字段与已有记录对照。','',
             '配合共度十四、十五的独立穷举以及共度至少十六的容量上界，目录中的 1909 个十七点核全部不能扩展到十九点 574 边。此结论的前提是候选含有给定目录内的诱导核。','',
             '完整重放可在 Windows 运行 `python -X utf8 replay13.py` 验证全表，或运行 `python -X utf8 finish_c13.py` 同时复算最重记录。C++ 使用 C++20。实际原始轨道证据在 full-c13 各阶段中。'])
    (HERE/'共度十三终核.md').write_text('\n'.join(body)+'\n',encoding='utf8')
    print(json.dumps(checks,indent=2))
if __name__=='__main__':main()
