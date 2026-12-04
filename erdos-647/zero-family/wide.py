from scan import run
# New coefficient/start pairs compared with initial scan.py. Families can overlap.
for args in [
    ('p23-extra77-wide',23,77,2_000_000_000,10_000_000_000,12),
    ('p29-extra77-wide',29,77,2_000_000_000,10_000_000_000,12),
    ('p31-extra7-wide',31,7,2_000_000_000,10_000_000_000,12),
    ('p29-extra1001-wide',29,1001,0,10_000_000_000,12),
    ('p31-plain-wide',31,1,185_000_000,10_000_000_000,12),
]:
    run(*args)
