import CubeData

namespace Coarse.Cube
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

def part1_0 : Batch :=
  ⟨721448,1024191,113,1431,[⟨798617,7948,2618⟩,⟨866626,8501,2637⟩,⟨933635,9055,2652⟩,⟨990408,9505,2666⟩,⟨1024191,9883,2677⟩]⟩
theorem ok_part1_0 : test part1_0 = true := by decide +kernel

def part1_1 : Batch :=
  ⟨1024191,1124045,127,1499,[⟨1090459,10333,2683⟩,⟨1124045,10777,2695⟩]⟩
theorem ok_part1_1 : test part1_1 = true := by decide +kernel

def part1_2 : Batch :=
  ⟨1124045,1285676,131,1603,[⟨1192492,11158,2700⟩,⟨1248344,11586,2711⟩,⟨1285676,11957,2720⟩]⟩
theorem ok_part1_2 : test part1_2 = true := by decide +kernel

def part1_3 : Batch :=
  ⟨1285676,1342809,137,1638,[⟨1342809,12488,2725⟩]⟩
theorem ok_part1_3 : test part1_3 = true := by decide +kernel

def batch1 : List Batch := [part1_0,part1_1,part1_2,part1_3]
theorem checked1 : run 1342809 721448 batch1 = true := by
  simp only [batch1,run,ok_part1_0,ok_part1_1,ok_part1_2,ok_part1_3,Bool.and_true]
  decide

#print axioms checked1
end Coarse.Cube
