import ATG

/-! Axiom audit for every named theorem in the project. -/

-- ATG.Contraction
#print axioms ATG.term_outer
#print axioms ATG.contract_rank
#print axioms ATG.target_contract
#print axioms ATG.exact_cost

-- ATG.Isolation
#print axioms ATG.Separates.weight_ne
#print axioms ATG.step_slice
#print axioms ATG.filter_slice
#print axioms ATG.isolate
#print axioms ATG.good_sub
#print axioms ATG.good_transfer
#print axioms ATG.saturated_disjoint

-- ATG.Generic
#print axioms ATG.push_inj
#print axioms ATG.generic_ne
#print axioms ATG.generic_sep
#print axioms ATG.generic_detect

-- ATG.Hamming
#print axioms ATG.sum_active
#print axioms ATG.output_passes
#print axioms ATG.fiber_bound
#print axioms ATG.deficit_total
#print axioms ATG.hamming_sharp
#print axioms ATG.hamming

-- ATG.Factor
#print axioms ATG.term_factor
#print axioms ATG.factored
#print axioms ATG.normalized
#print axioms ATG.step_realized
#print axioms ATG.block_separation

-- ATG.Ring
#print axioms ATG.RingData.expand
#print axioms ATG.network_expand
#print axioms ATG.ring_hamming
#print axioms ATG.Mask.apply_target
#print axioms ATG.Mask.apply_network
#print axioms ATG.masked_ring

-- ATG.Strict
#print axioms ATG.perm_H
#print axioms ATG.perm_V
#print axioms ATG.saturation_forces_full
#print axioms ATG.strict_cost
#print axioms ATG.strict_ring

-- ATG.Positive
#print axioms ATG.at_label
#print axioms ATG.off_label
#print axioms ATG.rect_unique
#print axioms ATG.support_cost
#print axioms ATG.RingData.term_nonneg
#print axioms ATG.nonneg_cost
#print axioms ATG.nonneg_full

-- ATG.Route
#print axioms ATG.aligned_unique
#print axioms ATG.target_aligned
#print axioms ATG.route_nonneg
#print axioms ATG.route_one
#print axioms ATG.route_eval

-- ATG.Packing
#print axioms ATG.decompose_target
#print axioms ATG.packing
#print axioms ATG.nonnegative_iff
#print axioms ATG.nonnegative_full_iff

-- ATG.Border
#print axioms ATG.witness_eval
#print axioms ATG.witness_target
#print axioms ATG.witness_vanish
#print axioms ATG.border_ring

-- ATG.Cross
#print axioms ATG.cross_self
#print axioms ATG.cross_identifies
#print axioms ATG.point_injective
#print axioms ATG.cross_injective
#print axioms ATG.off_cross
#print axioms ATG.term_cross
#print axioms ATG.reading_target
#print axioms ATG.target_off
#print axioms ATG.sum_points

-- ATG.Counting
#print axioms ATG.coords_output
#print axioms ATG.count_nocancel
#print axioms ATG.TermsNonneg.noCancel
#print axioms ATG.nonneg_terms
#print axioms ATG.count_nonneg

-- ATG.Closure
#print axioms ATG.closed_rank
#print axioms ATG.closed_passes
#print axioms ATG.border_passes
#print axioms ATG.Mask.passes
#print axioms ATG.border_hamming

-- ATG.Energy
#print axioms ATG.kernel_energy

-- ATG.Signs
#print axioms ATG.sign_step
#print axioms ATG.sign_energy

-- ATG.Compression
#print axioms ATG.sum_sliceEnergy
#print axioms ATG.compress
#print axioms ATG.signed_contract

-- ATG.Partial
#print axioms ATG.partial_energy

-- ATG.Frobenius
#print axioms ATG.contract_sub
#print axioms ATG.slice_bound
#print axioms ATG.frobenius
#print axioms ATG.Mask.frobenius
#print axioms ATG.border_frobenius
#print axioms ATG.ring_frobenius

-- ATG.Score
#print axioms ATG.label_point
#print axioms ATG.attenuate_point
#print axioms ATG.attenuate_else
#print axioms ATG.cross_pair
#print axioms ATG.score_term
#print axioms ATG.score_output
#print axioms ATG.cost_output
#print axioms ATG.score_budget

-- ATG.Threshold
#print axioms ATG.clip_test
#print axioms ATG.energy_queries
#print axioms ATG.cost_identity
#print axioms ATG.threshold_bound
#print axioms ATG.threshold_ring

-- ATG.Largest
#print axioms ATG.choose_largest

-- ATG.Trim
#print axioms ATG.trim_value
#print axioms ATG.trim_count
#print axioms ATG.trim_errors
#print axioms ATG.trim_energy

-- ATG.Optimal
#print axioms ATG.exists_top
#print axioms ATG.Top.certificate
#print axioms ATG.Top.best
#print axioms ATG.Top.attain
#print axioms ATG.optimal_nonnegative

-- ATG.FixedTest
#print axioms ATG.scale_bounds
#print axioms ATG.diagGap_large
#print axioms ATG.diagGap_small
#print axioms ATG.diagGap_spec
#print axioms ATG.split_gap
#print axioms ATG.cutoff_equality

-- ATG.Grid
#print axioms ATG.pair_rigid
#print axioms ATG.grid_sum
#print axioms ATG.score_eq_iff_grid

-- ATG.Exclusive
#print axioms ATG.Exclusive.value
#print axioms ATG.sq_sum_spec
#print axioms ATG.attenuate_pos
#print axioms ATG.exclusive_iff
#print axioms ATG.budget_eq_iff

-- ATG.Equality
#print axioms ATG.equality_iff
#print axioms ATG.Top.equality_iff
#print axioms ATG.in_block
#print axioms ATG.block_size
#print axioms ATG.Tight.support
#print axioms ATG.Tight.weight
#print axioms ATG.Tight.value
#print axioms ATG.Tight.mass_pos
#print axioms ATG.Tight.nonempty

-- ATG.Blocks
#print axioms ATG.Tight.mass_single
#print axioms ATG.Tight.mass_split
#print axioms ATG.Tight.single
#print axioms ATG.Tight.split
#print axioms ATG.Tight.patch

-- ATG.ExtraErrors
#print axioms ATG.hits_sub
#print axioms ATG.deletion_count
#print axioms ATG.no_extras

-- ATG.BlockCount
#print axioms ATG.Tight.hit_count
#print axioms ATG.Tight.mistake
#print axioms ATG.Tight.extra_count
#print axioms ATG.surcharge_eq
#print axioms ATG.Tight.error_count

-- ATG.Penalty
#print axioms ATG.penalty_super
#print axioms ATG.surcharge_bounds
#print axioms ATG.surcharge_total
#print axioms ATG.Tight.hit_bounds
#print axioms ATG.Tight.gap

-- ATG.Opposite
#print axioms ATG.cross_oriented
#print axioms ATG.RingData.opposite_pos
#print axioms ATG.RingData.flip_expand
#print axioms ATG.Tight.no_reverse
#print axioms ATG.Tight.one_per_address
#print axioms ATG.Tight.address_bound

-- ATG.MaskedOpt
#print axioms ATG.Mask.erase_nonneg
#print axioms ATG.Mask.losses
#print axioms ATG.Mask.weight_binary
#print axioms ATG.Mask.clipped
#print axioms ATG.Mask.lower
#print axioms ATG.Mask.trim_fixed
#print axioms ATG.Mask.trim_loss
#print axioms ATG.Mask.attain

-- ATG.Capacity
#print axioms ATG.Tight.capacity
#print axioms ATG.Mask.tight_iff
#print axioms ATG.Mask.capacity

-- ATG.Stability
#print axioms ATG.boost_value
#print axioms ATG.target_boost
#print axioms ATG.interpolate_energy
#print axioms ATG.Cutoff.inflated
#print axioms ATG.energy_le_zero
#print axioms ATG.Cutoff.stability
#print axioms ATG.Cutoff.unique

-- ATG.Sharpness
#print axioms ATG.relocate_value
#print axioms ATG.energy_labels
#print axioms ATG.relocation_losses
#print axioms ATG.Cutoff.sharp

-- ATG.Gap
#print axioms ATG.exists_cutoff
#print axioms ATG.energy_nonneg
#print axioms ATG.Cutoff.constant_iff
#print axioms ATG.Cutoff.unique_iff

-- ATG.Collision
#print axioms ATG.representatives
#print axioms ATG.crossed_pairs
#print axioms ATG.collision_bound
#print axioms ATG.hamming_stability
#print axioms ATG.hamming_optimal_iff

-- ATG.Winners
#print axioms ATG.Mask.winners_iff
#print axioms ATG.Mask.winner_energy
#print axioms ATG.trim_injective
#print axioms ATG.Mask.winner_count

-- ATG.Blend
#print axioms ATG.Blend.cell
#print axioms ATG.Blend.rectangle_value
#print axioms ATG.Blend.unit_sum
#print axioms ATG.Blend.unit_trim
#print axioms ATG.Blend.mix_value

-- ATG.BlendRoute
#print axioms ATG.Blend.line_nonneg
#print axioms ATG.Blend.channel
#print axioms ATG.Blend.slot_value
#print axioms ATG.Blend.realize

-- ATG.BlendLoss
#print axioms ATG.Blend.active_one
#print axioms ATG.Blend.unit_point
#print axioms ATG.Blend.mix_read
#print axioms ATG.Blend.mix_energy

-- ATG.Curve
#print axioms ATG.Blend.valid_point
#print axioms ATG.Blend.masked_energy_le
#print axioms ATG.Blend.nonwinner
#print axioms ATG.Blend.curve

-- ATG.Thin
#print axioms ATG.Blend.exists_port
#print axioms ATG.Blend.tile_inj
#print axioms ATG.Blend.slim_channel
#print axioms ATG.Blend.writer_pos
#print axioms ATG.Blend.reader_pos
#print axioms ATG.Blend.thin_nonneg
#print axioms ATG.Blend.thin_slot
#print axioms ATG.Blend.panel_card
#print axioms ATG.Blend.thin_eval

-- ATG.BlendErrors
#print axioms ATG.Blend.valid_cross
#print axioms ATG.Blend.mix_fixed
#print axioms ATG.Blend.mix_errors

-- ATG.Plain
#print axioms ATG.Blend.plain_nonneg
#print axioms ATG.Blend.plain_slot
#print axioms ATG.Blend.plain_eval
#print axioms ATG.Blend.panel_attain

-- ATG.Oriented
#print axioms ATG.Blend.directed_nonneg
#print axioms ATG.Blend.directed_eval

-- ATG.PanelCurve
#print axioms ATG.Blend.panel_curve_in
#print axioms ATG.Blend.panel_curve

-- ATG.Examples
#print axioms ATG.ring34
#print axioms ATG.binary34
#print axioms ATG.errors34
#print axioms ATG.noTwoAtFour
#print axioms ATG.nonnegative34
#print axioms ATG.masked_nonnegative34

-- ATG.SurveyCount
#print axioms ATG.Survey.mem_cylinder
#print axioms ATG.Survey.mem_prepend
#print axioms ATG.Survey.unique_prepend
#print axioms ATG.Survey.count_from_lists

-- ATG.Area
#print axioms ATG.Survey.small_iff
#print axioms ATG.Survey.translate_det
#print axioms ATG.Survey.failed_iff

-- ATG.Coordinates
#print axioms ATG.Survey.labelsA0
#print axioms ATG.Survey.labelsA1
#print axioms ATG.Survey.labelsA2
#print axioms ATG.Survey.nodupA
#print axioms ATG.Survey.labelsB0
#print axioms ATG.Survey.labelsB1
#print axioms ATG.Survey.labelsB2
#print axioms ATG.Survey.nodupB
#print axioms ATG.Survey.labelsC0
#print axioms ATG.Survey.labelsC1
#print axioms ATG.Survey.labelsC2
#print axioms ATG.Survey.nodupC
#print axioms ATG.Survey.labelsD0
#print axioms ATG.Survey.labelsD1
#print axioms ATG.Survey.labelsD2
#print axioms ATG.Survey.nodupD

-- ATG.Cameras
#print axioms ATG.Survey.checkA
#print axioms ATG.Survey.checkB
#print axioms ATG.Survey.checkC
#print axioms ATG.Survey.checkD

-- ATG.Tally
#print axioms ATG.Survey.excluded_count
#print axioms ATG.Survey.list_count

-- ATG.Survey
#print axioms ATG.Survey.count
#print axioms ATG.Survey.two_errors
#print axioms ATG.Survey.two_energy
#print axioms ATG.Survey.two_border_errors
#print axioms ATG.Survey.two_border_energy
#print axioms ATG.Survey.nonneg_lower
#print axioms ATG.Survey.nonneg_attain
#print axioms ATG.Survey.nonneg_exact

-- ATG.SurveyWinners
#print axioms ATG.Survey.two_kept
#print axioms ATG.Survey.two_winner_count
#print axioms ATG.Survey.two_winner_iff
#print axioms ATG.Survey.two_winner_loss

-- ATG.SurveyTiles
#print axioms ATG.Survey.tiles_clear
#print axioms ATG.Survey.tile_live
#print axioms ATG.Survey.tag_inj

-- ATG.SurveyCurve
#print axioms ATG.Survey.retained
#print axioms ATG.Survey.panel_live
#print axioms ATG.Survey.extra_live
#print axioms ATG.Survey.extra_out
#print axioms ATG.Survey.two_curve
#print axioms ATG.Survey.standard_curve

-- ATG.SurveyCapacity
#print axioms ATG.Survey.capacity
#print axioms ATG.Survey.joint_minimum_iff
#print axioms ATG.Survey.energy_minimum_iff
#print axioms ATG.Survey.separation_iff
#print axioms ATG.Survey.first_two_levels

-- ATG.Patch
#print axioms ATG.Patch.vertical_cell
#print axioms ATG.Patch.expand
#print axioms ATG.Patch.entry
#print axioms ATG.Patch.diag
#print axioms ATG.Patch.locate
#print axioms ATG.Patch.atom_grid
#print axioms ATG.Patch.Profile.positive
#print axioms ATG.Patch.Profile.tight
#print axioms ATG.Patch.Profile.fixed

-- ATG.PatchRoute
#print axioms ATG.Patch.patch_channel
#print axioms ATG.Patch.Profile.route_nonneg
#print axioms ATG.Patch.Profile.slots
#print axioms ATG.Patch.Profile.realize

-- ATG.Allocate
#print axioms ATG.Patch.allocate
#print axioms ATG.Patch.uniform

-- ATG.Levels
#print axioms ATG.Tight.levels
#print axioms ATG.Mask.realize_levels
#print axioms ATG.Mask.level_iff

-- ATG.Balance
#print axioms ATG.penalty_step
#print axioms ATG.penalty_tangent
#print axioms ATG.penalty_sum_upper
#print axioms ATG.penalty_mono
#print axioms ATG.penalty_sum_lower
#print axioms ATG.balanced_exists
#print axioms ATG.concentrated_exists

-- ATG.Extremes
#print axioms ATG.Mask.level_extremes
#print axioms ATG.Mask.worst

-- ATG.SurveyLevels
#print axioms ATG.Survey.levels
#print axioms ATG.Survey.all_hits
#print axioms ATG.Survey.worst

-- ATG.Prescribed
#print axioms ATG.vertical_nonneg
#print axioms ATG.vertical_slot
#print axioms ATG.vertical_eq
#print axioms ATG.prescribed_iff
#print axioms ATG.Mask.fixedWinners_eq

-- ATG.DirectedLevels
#print axioms ATG.Mask.directedAt_eq
#print axioms ATG.Mask.directed_all

-- ATG.Package
#print axioms ATG.Survey.hv_order
#print axioms ATG.Survey.package_winners
#print axioms ATG.Survey.package_joint
#print axioms ATG.Survey.package_curve
#print axioms ATG.Survey.package_first_two
#print axioms ATG.Survey.standard_package
#print axioms ATG.Survey.large_package_all_hits

-- The full statements of the main conclusions.
#check ATG.strict_ring
#check ATG.border_ring
#check ATG.border_hamming
#check ATG.border_frobenius
#check ATG.nonnegative_iff
#check ATG.optimal_nonnegative
#check ATG.Mask.lower
#check ATG.Mask.attain
#check ATG.Survey.count
#check ATG.Survey.two_errors
#check ATG.Survey.two_energy
#check ATG.Survey.nonneg_lower
#check ATG.Survey.nonneg_attain
#check ATG.Survey.nonneg_exact
#check ATG.Cutoff.constant_iff
#check ATG.Cutoff.unique_iff
#check ATG.collision_bound
#check ATG.hamming_optimal_iff
#check ATG.Mask.winner_count
#check ATG.Survey.two_winner_count
#check ATG.Survey.two_curve
#check ATG.Survey.standard_curve
#check ATG.split_gap
#check ATG.score_eq_iff_grid
#check ATG.Top.equality_iff
#check ATG.Tight.single
#check ATG.Tight.split
#check ATG.Tight.patch
#check ATG.Tight.error_count
#check ATG.Tight.hit_bounds
#check ATG.Tight.address_bound
#check ATG.Mask.capacity
#check ATG.Survey.joint_minimum_iff
#check ATG.Survey.separation_iff
#check ATG.Survey.first_two_levels
#check ATG.Mask.realize_levels
#check ATG.Mask.level_iff
#check ATG.Mask.level_extremes
#check ATG.Mask.worst
#check ATG.Survey.levels
#check ATG.Survey.all_hits
#check ATG.Survey.worst
#check ATG.prescribed_iff
#check ATG.Mask.fixedWinners_eq
#check ATG.Mask.directedAt_eq
#check ATG.Survey.hv_order
#check ATG.Survey.package_winners
#check ATG.Survey.package_joint
#check ATG.Survey.package_curve
#check ATG.Survey.package_first_two
#check ATG.Survey.standard_package
#check ATG.Survey.large_package_all_hits
