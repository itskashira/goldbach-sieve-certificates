import CubeData

namespace Coarse.Cube
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

def part2_0 : Batch :=
  ⟨1342809,1653974,139,1818,[⟨1425603,13019,2733⟩,⟨1489645,13495,2744⟩,⟨1553525,13992,2752⟩,⟨1601881,14344,2760⟩,⟨1650241,14713,2766⟩,⟨1653974,15078,2771⟩]⟩
theorem ok_part2_0 : test part2_0 = true := by decide +kernel

def part2_1 : Batch :=
  ⟨1653974,1721475,149,1855,[⟨1721475,15355,2772⟩]⟩
theorem ok_part2_1 : test part2_1 = true := by decide +kernel

def part2_2 : Batch :=
  ⟨1721475,1934946,151,1967,[⟨1814332,16025,2779⟩,⟨1896405,16630,2789⟩,⟨1934946,17091,2797⟩]⟩
theorem ok_part2_2 : test part2_2 = true := by decide +kernel

def batch2 : List Batch := [part2_0,part2_1,part2_2]
theorem checked2 : run 1934946 1342809 batch2 = true := by
  simp only [batch2,run,ok_part2_0,ok_part2_1,ok_part2_2,Bool.and_true]
  decide

#print axioms checked2
end Coarse.Cube
