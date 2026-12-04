from pathlib import Path
import json
d=Path(__file__).resolve().parent
initial=[
 [7,151200,5000000,239,11,0,0,None],
 [19,6983776800,5000000,898,109,7,7,10000019528255855498400],
 [31,144403552893600,5000000,1416,176,16,7,10237822154966980173600],
 [37,5342931457063200,5000000,1553,213,26,8,31395449932768271750400],
 [41,219060189739591200,1000000,282,33,3,6,45247758431471520724800]]
deep=[
 [37,5342931457063200,6871632,180000000,5,{'6':5},941972878475837150342400],
 [31,144403552893600,74250374,180000000,9,{'6':6,'9':2,'11':1},34541086098951835603200],
 [41,219060189739591200,1045650,12000000,0,{},None]]
(d/'initial-results.json').write_text(json.dumps(dict(columns=['pmax','B','count','pass4','pass5','pass6','best_prefix_among_pass6','sample_best_n'],families=initial),indent=2)+'\n',encoding='utf8')
(d/'deep-results.json').write_text(json.dumps(dict(columns=['pmax','B','first_t','count','prime_tuple_1_2_3_4_5_6_8_9','exact_prefix_for_survivors','sample_best_n'],families=deep),indent=2)+'\n',encoding='utf8')
