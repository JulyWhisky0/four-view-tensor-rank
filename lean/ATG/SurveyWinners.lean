import ATG.Winners
import ATG.Survey

namespace ATG.Survey

theorem two_kept : mask.kept (Fin 2) = 2312 := by
  rw [Mask.kept,count,ZMod.card,Fintype.card_fin]
  decide

/-- Exact number of effective outputs, with invalid inputs set to zero. -/
theorem two_winner_count :
    (mask.winners (Fin 2)).ncard = Nat.choose 1333922 2312 := by
  rw [mask.winner_count,count,two_kept]

theorem two_winner_iff (Y : Tensor (ZMod 34) ℝ) :
    Y ∈ mask.winners (Fin 2) ↔ ∃ S ⊆ liveSet (K := ℝ) mask.weight,
      S.card = 2312 ∧ Y = target (trim mask.weight S) := by
  rw [mask.winners_iff,two_kept]

theorem two_winner_loss {Y : Tensor (ZMod 34) ℝ} (h : Y ∈ mask.winners (Fin 2)) :
    energy (target mask.weight - Y) = 1331610 := by
  rw [mask.winner_energy h,count,ZMod.card,Fintype.card_fin]
  norm_num

end ATG.Survey
