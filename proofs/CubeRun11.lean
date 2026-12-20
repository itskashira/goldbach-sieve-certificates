import CubeData

namespace Coarse.Cube
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

def batch11 : List Batch := [
  ⟨4696965,5000000,211,3162,[⟨4809841,37345,2964⟩,⟨4928173,38135,2969⟩,⟨5000000,38737,2973⟩]⟩]

theorem checked11 : run 5000000 4696965 batch11 = true := by
  decide +kernel

#print axioms checked11
end Coarse.Cube
