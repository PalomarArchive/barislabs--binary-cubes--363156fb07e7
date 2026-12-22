module

public import Cubes.Finish
public import Cubes.Cover

@[expose] public section

namespace Cubes

/-- Exactly 26,778 naturals need more than eight binary cubes. The last is 1,076,424. -/
theorem eight : Exact 8 26778 1076424 := (counts_of_cover cover).1

/-- Exactly 4,921 naturals need more than nine binary cubes. The last is 147,615. -/
theorem nine : Exact 9 4921 147615 := (counts_of_cover cover).2

end Cubes

