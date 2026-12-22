import ATG.Coordinates

namespace ATG.Survey

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem excluded_count :
    (excluded missA missB missC missD).length = 2414 := by decide +kernel

theorem list_count (K : Type) [Field K] [DecidableEq K] :
    countLabels (K := K) (fromLists missA missB missC missD).weight = 1333922 := by
  rw [count_from_lists K nodupA nodupB nodupC nodupD, excluded_count]
  decide

end ATG.Survey
