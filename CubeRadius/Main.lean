module
public import CubeRadius.Upper
public import CubeRadius.Lower

public section
namespace CubeRadius

theorem radiusOrder : RadiusOrder := radiusOrder_of_bounds universalUpper witnessLower

theorem main : Goal := ⟨universalUpper, witnessLower, radiusOrder, gaussianLower⟩

end CubeRadius
