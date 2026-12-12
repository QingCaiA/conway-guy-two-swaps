import TwoSwaps.Exhaust

namespace TwoSwaps

set_option maxHeartbeats 200000000
set_option maxRecDepth 8192

def entries13 : List Entry := [(2282,2284,1999,2567), (2282,2284,1997,2569)]

theorem certificate13 : certify 13 12 entries13 = true := by decide +kernel

def entries14 : List Entry := [(4482,4484,4199,4767)]

theorem certificate14 : certify 14 13 entries14 = true := by decide +kernel

def entries15 : List Entry := [(8805,8807,8522,9090)]

theorem certificate15 : certify 15 14 entries15 = true := by decide +kernel

def entries16 : List Entry := [(17303,17305,17020,17588)]

theorem certificate16 : certify 16 15 entries16 = true := by decide +kernel

end TwoSwaps
