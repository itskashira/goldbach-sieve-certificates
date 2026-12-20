import CubeLogic
import CubeRun00
import CubeRun01
import CubeRun02
import CubeRun03
import CubeRun04
import CubeRun05
import CubeRun06
import CubeRun07
import CubeRun08
import CubeRun09
import CubeRun10
import CubeRun11

namespace Coarse.Cube

theorem entire {n : ℕ} (low : 3≤n) (high : n<5000000) : guarantee n := by
  by_cases h0 : n<721448
  · exact runs checked0 (by omega) h0
  by_cases h1 : n<1342809
  · exact runs checked1 (by omega) h1
  by_cases h2 : n<1934946
  · exact runs checked2 (by omega) h2
  by_cases h3 : n<2328731
  · exact runs checked3 (by omega) h3
  by_cases h4 : n<2867669
  · exact runs checked4 (by omega) h4
  by_cases h5 : n<2964870
  · exact runs checked5 (by omega) h5
  by_cases h6 : n<3483935
  · exact runs checked6 (by omega) h6
  by_cases h7 : n<3594528
  · exact runs checked7 (by omega) h7
  by_cases h8 : n<3822686
  · exact runs checked8 (by omega) h8
  by_cases h9 : n<3940299
  · exact runs checked9 (by omega) h9
  by_cases h10 : n<4696965
  · exact runs checked10 (by omega) h10
  exact runs checked11 (by omega) high

#print axioms entire
end Coarse.Cube
