import CubeData

namespace Coarse.Cube
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

def batch8 : List Batch := [
  ⟨3594528,3822686,193,2765,[⟨3720704,29868,2915⟩,⟨3822686,30636,2921⟩]⟩]

theorem checked8 : run 3822686 3594528 batch8 = true := by
  decide +kernel

#print axioms checked8
end Coarse.Cube
