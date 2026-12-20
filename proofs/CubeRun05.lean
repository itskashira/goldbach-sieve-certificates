import CubeData

namespace Coarse.Cube
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

def batch5 : List Batch := [
  ⟨2867669,2964870,179,2435,[⟨2964870,24513,2873⟩]⟩]

theorem checked5 : run 2964870 2867669 batch5 = true := by
  decide +kernel

#print axioms checked5
end Coarse.Cube
