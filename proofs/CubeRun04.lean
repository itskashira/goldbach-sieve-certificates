import CubeData

namespace Coarse.Cube
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

def part4_0 : Batch :=
  ⟨2328731,2588858,167,2275,[⟨2439861,20707,2835⟩,⟨2533278,21379,2843⟩,⟨2588858,21868,2850⟩]⟩
theorem ok_part4_0 : test part4_0 = true := by decide +kernel

def part4_1 : Batch :=
  ⟨2588858,2867669,173,2394,[⟨2693110,22553,2854⟩,⟨2787003,23209,2862⟩,⟨2856100,23685,2868⟩,⟨2867669,24102,2873⟩]⟩
theorem ok_part4_1 : test part4_1 = true := by decide +kernel

def batch4 : List Batch := [part4_0,part4_1]
theorem checked4 : run 2867669 2328731 batch4 = true := by
  simp only [batch4,run,ok_part4_0,ok_part4_1,Bool.and_true]
  decide

#print axioms checked4
end Coarse.Cube
