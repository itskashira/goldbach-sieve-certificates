import CubeData

namespace Coarse.Cube
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

def batch6 : List Batch := [
  ⟨2964870,3483935,181,2639,[⟨3084381,25383,2879⟩,⟨3191356,26118,2887⟩,⟨3284512,26769,2893⟩,⟨3363469,27318,2898⟩,⟨3432659,27784,2903⟩,⟨3483935,28213,2906⟩]⟩]

theorem checked6 : run 3483935 2964870 batch6 = true := by
  decide +kernel

#print axioms checked6
end Coarse.Cube
