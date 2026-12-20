import CubeData

namespace Coarse.Cube
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

def batch10 : List Batch := [
  ⟨3940299,4696965,199,3064,[⟨4102489,32552,2932⟩,⟨4255191,33603,2939⟩,⟨4385034,34464,2946⟩,⟨4511377,35313,2952⟩,⟨4616532,36014,2957⟩,⟨4693683,36517,2961⟩,⟨4696965,36933,2964⟩]⟩]

theorem checked10 : run 4696965 3940299 batch10 = true := by
  decide +kernel

#print axioms checked10
end Coarse.Cube
