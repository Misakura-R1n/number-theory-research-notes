import sys
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'k8-17-count'))
import factor
factor.HERE=here
factor.main()
