import CubeData

namespace Coarse.Cube
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

def batch9 : List Batch := [
  ⟨3822686,3940299,197,2807,[⟨3940299,31573,2926⟩]⟩]

theorem checked9 : run 3940299 3822686 batch9 = true := by
  decide +kernel

#print axioms checked9
end Coarse.Cube
