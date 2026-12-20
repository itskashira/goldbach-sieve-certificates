import CSignal

namespace Coarse
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

theorem check61 : (signal 61 &&& aim = aim) ∧ readLane 61 4998771 = 8388608 := by
  decide +kernel

theorem check60 : readLane 60 4998771 = 8384730 := by
  decide +kernel

#print axioms check61
#print axioms check60
end Coarse
