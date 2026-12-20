import CubeData

namespace Coarse.Cube
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

def part3_0 : Batch :=
  ⟨1934946,2165373,157,2081,[⟨2023292,17591,2801⟩,⟨2098719,18143,2809⟩,⟨2163018,18606,2816⟩,⟨2165373,19137,2821⟩]⟩
theorem ok_part3_0 : test part3_0 = true := by decide +kernel

def part3_1 : Batch :=
  ⟨2165373,2328731,163,2158,[⟨2261123,19381,2821⟩,⟨2328731,19971,2829⟩]⟩
theorem ok_part3_1 : test part3_1 = true := by decide +kernel

def batch3 : List Batch := [part3_0,part3_1]
theorem checked3 : run 2328731 1934946 batch3 = true := by
  simp only [batch3,run,ok_part3_0,ok_part3_1,Bool.and_true]
  decide

#print axioms checked3
end Coarse.Cube
