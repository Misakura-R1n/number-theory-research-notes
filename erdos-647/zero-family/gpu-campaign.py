from scan import run
SPAN=100_000_000_000
# Cover different zero classes, and move the seed after previous campaigns.
for last in [24,16]:
    for ix,(p,boost) in enumerate([(19,77),(23,7),(23,77),(23,1001),(29,7),(29,77),(31,7),(31,77)]):
        skip=(35_000_000_000 if last==16 else 135_000_000_000)
        run(f'gpu-p{p}-b{boost}-k{last}',p,boost,skip,SPAN,last,True)
