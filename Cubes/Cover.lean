module

public import Cubes.Cert.Case00
public import Cubes.Cert.Case01
public import Cubes.Cert.Case02
public import Cubes.Cert.Case03
public import Cubes.Cert.Case04
public import Cubes.Cert.Case05
public import Cubes.Cert.Case06
public import Cubes.Cert.Case07
public import Cubes.Cert.Case08
public import Cubes.Cert.Case09
public import Cubes.Cert.Case10
public import Cubes.Cert.Case11

@[expose] public section

namespace Cubes

theorem cover : Cover := by
  apply cover_of_full
  intro p r z hp hr hz hz'
  have h : z = 1 ∨ z = 2 := by omega
  have k : p = 0 ∨ p = 1 := by omega
  have j : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases h with rfl | rfl <;> rcases k with rfl | rfl <;> rcases j with rfl | rfl | rfl
  · exact verifiedCase00
  · exact verifiedCase01
  · exact verifiedCase02
  · exact verifiedCase03
  · exact verifiedCase04
  · exact verifiedCase05
  · exact verifiedCase06
  · exact verifiedCase07
  · exact verifiedCase08
  · exact verifiedCase09
  · exact verifiedCase10
  · exact verifiedCase11

end Cubes
