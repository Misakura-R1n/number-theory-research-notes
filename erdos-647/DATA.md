# 第 647 题复算材料

下载 [区间及定向搜索数据 ZIP](https://github.com/Misakura-R1n/number-theory-research-notes/releases/download/research-2026-12-05/erdos-647-computation.zip)，解压到本目录。包内含连续筛查的各余类、每个幸存整数的排除证书、独立 CPU 复核及定向等差数列的候选数据。每个成员的 SHA-256 列在 [DATA-SHA256SUMS](DATA-SHA256SUMS)。压缩包为 170,268,072 字节，其 SHA-256 为 `45f33204f2439090c4b29c54b0b18a9823bf4cdd8ef85fd63d3c0bffe6ee6f11`。

在本目录复核首个宽度为 10¹⁹ 的区间，可使用 Python 3.11 或以上版本。

```sh
python continuous-audit/verify_campaign.py continuous-10000000000000000000000-10000000000000000000 continuous-audit/points-1e19.jsonl verified-first-window.json
```

发布时重放了上述命令。复核器确认 41 个余类中的 3,522,449,342,880 个参数，175,720 个筛余整数各有一个有效的排除见证。全宽区间的历史数值报告见 [audit-1e20.json](continuous-audit/audit-1e20.json)。闭区间的机器定理、编码方法及重放命令见 [formal-window](formal-window/README.md)。这两种核验覆盖的宽度分别为 10²⁰ 和 10¹²。
