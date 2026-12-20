import CubeData

namespace Coarse.Cube
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

def batch7 : List Batch := [
  ⟨3483935,3594528,191,2681,[⟨3571667,28790,2909⟩,⟨3594528,29383,2914⟩]⟩]

theorem checked7 : run 3594528 3483935 batch7 = true := by
  decide +kernel

#print axioms checked7
end Coarse.Cube
