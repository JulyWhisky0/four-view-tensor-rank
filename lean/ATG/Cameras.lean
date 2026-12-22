import ATG.Coordinates

/-!
# Every local area comparison is recomputed by the Lean kernel

The right-hand lists are compact proposed answers. Equality checks the
entire ordered result, ruling out both extra and missing exclusions.
-/
namespace ATG.Survey

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem checkA : failed obsA0 obsA1 obsA2 = missA := by decide +kernel

theorem checkB : failed obsB0 obsB1 obsB2 = missB := by decide +kernel

theorem checkC : failed obsC0 obsC1 obsC2 = missC := by decide +kernel

theorem checkD : failed obsD0 obsD1 obsD2 = missD := by decide +kernel

end ATG.Survey
