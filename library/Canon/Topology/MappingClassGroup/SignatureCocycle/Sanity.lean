import Canon.Lemmas.Surface.FlatTorusClass
import Canon.Lemmas.Topology.MappingTorus.Quotient
import Canon.Manifold.Models.ClosedBall
import Canon.Topology.MappingClassGroup.SignatureCocycle

/-!
# Tests for mapping tori

The only identifications are those of `(x, 0)` with `(f x, 1)`.  The mapping torus is a bundle over
the circle with fibre `X`, and it is the quotient of `X × ℝ` by the integers.  For a matrix of
`SL(2, ℤ)` it is the torus bundle with this monodromy.

The closed ball fills its boundary sphere, and a line has no filling.
-/

noncomputable section

namespace MappingClassGroup
namespace SignatureCocycleSanity

open Set Topology Manifold
open scoped ContDiff

section MappingTorus

/-- The gluing rule of the mapping torus: the bottom point `(s, 0)` and the top point `(g s, 1)`
are one and the same point of `M_g`. -/
theorem mappingTorus_mk_zero {S : Type*} [TopologicalSpace S]
    (g : S ≃ₜ S) (s : S) :
    (Quot.mk _ (s, 0) : g.MappingTorus) = Quot.mk _ (g s, 1) :=
  Quot.sound ⟨rfl, rfl, rfl⟩

/-- For the identity of a two-point space the mapping torus consists of two separate circles; in
particular `(true, 0)` and `(false, 1)` remain different points. -/
theorem mappingTorus_refl_ne :
    (Quot.mk _ (true, 0) : (Homeomorph.refl Bool).MappingTorus) ≠
      Quot.mk _ (false, 1) := by
  intro glued
  -- the map recording which of the two circles a point lies on
  let circ : (Homeomorph.refl Bool).MappingTorus → Bool :=
    Quot.lift (fun c : Bool × unitInterval => c.1) (fun _ _ r => r.2.2.symm)
  have agree := congrArg circ glued
  exact absurd (show true = false from agree) (by decide)

/-- If `S` is empty, then so is the mapping torus of any self-homeomorphism of `S`. -/
theorem isEmpty_mappingTorus {S : Type*} [TopologicalSpace S]
    [IsEmpty S] (g : S ≃ₜ S) : IsEmpty g.MappingTorus := by
  constructor
  rintro ⟨c⟩
  exact IsEmpty.false c.1

/-- Link. The library also builds the mapping torus as `MappingTorusB g`, the quotient of `S × ℝ`
by an action of the integers. That space and `g.MappingTorus` are homeomorphic, by a map which
respects the two projections from the cylinder `S × [0, 1]`. -/
theorem mappingTorus_homeomorph_mappingTorusB {S : Type*}
    [TopologicalSpace S] (g : S ≃ₜ S) :
    ∃ E : g.MappingTorus ≃ₜ MappingTorusB g, ∀ (s : S) (a : unitInterval),
      E (Quot.mk _ (s, a)) = MappingTorusB.mk g (s, (a : ℝ)) := by
  have pres := MappingTorusB.isPresentation_mk g
  -- glued points of the cylinder have the same image
  have compat : ∀ c d : S × unitInterval, Homeomorph.MappingTorus.Rel g c d →
      MappingTorusB.mk g (c.1, (c.2 : ℝ)) = MappingTorusB.mk g (d.1, (d.2 : ℝ)) := by
    rintro c d ⟨lo, hi, over⟩
    refine (pres.apply_eq_iff_of_mem_Icc c.2.2 d.2.2).2 (Or.inr (Or.inl ?_))
    exact ⟨congrArg Subtype.val lo, congrArg Subtype.val hi, over⟩
  have cyl_cont : Continuous
      fun c : S × unitInterval => MappingTorusB.mk g (c.1, (c.2 : ℝ)) :=
    pres.continuous.comp (by fun_prop)
  let desc : g.MappingTorus → MappingTorusB g :=
    Quot.lift (fun c : S × unitInterval => MappingTorusB.mk g (c.1, (c.2 : ℝ))) compat
  have desc_cont : Continuous desc := continuous_quot_lift compat cyl_cont
  have quo : IsQuotientMap desc := by
    refine IsQuotientMap.of_comp (f := Quot.mk _) continuous_quot_mk desc_cont ?_
    exact pres.isQuotientMap_restrict_Icc
  have desc_inj : Function.Injective desc := by
    rintro ⟨c⟩ ⟨d⟩ same
    have same' : MappingTorusB.mk g (c.1, (c.2 : ℝ)) =
      MappingTorusB.mk g (d.1, (d.2 : ℝ)) := same
    rcases (pres.apply_eq_iff_of_mem_Icc c.2.2 d.2.2).1 same' with ⟨pt, ht⟩ | up | down
    · exact congrArg (Quot.mk _) (Prod.ext pt (Subtype.ext ht))
    · exact Quot.sound ⟨Subtype.ext up.1, Subtype.ext up.2.1, up.2.2⟩
    · refine Eq.symm ?_
      exact Quot.sound ⟨Subtype.ext down.2.1, Subtype.ext down.1, down.2.2⟩
  -- being injective, the quotient map is open
  have desc_open : IsOpenMap desc := by
    intro U hU
    have back : desc ⁻¹' (desc '' U) = U := Set.preimage_image_eq U desc_inj
    refine quo.isOpen_preimage.1 ?_
    rwa [back]
  refine ⟨Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective desc ⟨desc_inj, quo.surjective⟩) desc_cont desc_open, ?_⟩
  exact fun _ _ => rfl

end MappingTorus

section MappingTorusMore

variable {S : Type*} [TopologicalSpace S]
variable (g : S ≃ₜ S)

/-- Complete description of the identifications in `M_g`: distinct points of `S × [0, 1]` become
equal only if one of them is some `(s, 0)` and the other is the corresponding `(g s, 1)`. -/
theorem mappingTorus_mk_eq_mk_iff (c d : S × unitInterval) :
    (Quot.mk _ c : g.MappingTorus) = Quot.mk _ d ↔ c = d ∨
      (c.2 = 0 ∧ d.2 = 1 ∧ d.1 = g c.1) ∨
      (d.2 = 0 ∧ c.2 = 1 ∧ c.1 = g d.1) := by
  constructor
  · intro same
    -- compare the two points in the other model of the mapping torus
    obtain ⟨E, hE⟩ := mappingTorus_homeomorph_mappingTorusB g
    have image : MappingTorusB.mk g (c.1, (c.2 : ℝ)) =
        MappingTorusB.mk g (d.1, (d.2 : ℝ)) :=
      calc MappingTorusB.mk g (c.1, (c.2 : ℝ)) = E (Quot.mk _ c) := (hE c.1 c.2).symm
        _ = E (Quot.mk _ d) := congrArg E same
        _ = MappingTorusB.mk g (d.1, (d.2 : ℝ)) := hE d.1 d.2
    rcases ((MappingTorusB.isPresentation_mk g).apply_eq_iff_of_mem_Icc c.2.2 d.2.2).1 image
      with ⟨pt, ht⟩ | ⟨lo, hi, over⟩ | ⟨hi, lo, over⟩
    · exact Or.inl (Prod.ext pt (Subtype.ext ht))
    · exact Or.inr (Or.inl ⟨Subtype.ext lo, Subtype.ext hi, over⟩)
    · exact Or.inr (Or.inr ⟨Subtype.ext lo, Subtype.ext hi, over⟩)
  · rintro (rfl | up | down)
    · rfl
    · exact Quot.sound up
    · refine Eq.symm ?_
      exact Quot.sound down

/-- A bottom point `(a, 0)` meets a top point `(b, 1)` in `M_g` if and only if `b = g a`. -/
theorem mappingTorus_mk_zero_eq_mk_one_iff (a b : S) :
    (Quot.mk _ (a, 0) : g.MappingTorus) = Quot.mk _ (b, 1) ↔
      b = g a := by
  refine ⟨fun glued => ?_, fun over => ?_⟩
  · obtain same | ⟨-, -, over⟩ | ⟨bad, -, -⟩ := (mappingTorus_mk_eq_mk_iff g _ _).1 glued
    · exact absurd (Prod.ext_iff.1 same).2 zero_ne_one
    · exact over
    · exact absurd bad one_ne_zero
  · subst over
    exact mappingTorus_mk_zero g a

/-- Take three points rotated by `0 ↦ 1 ↦ 2 ↦ 0`. Among the top points of the mapping torus,
`(0, 0)` equals `(1, 1)` only, and not `(0, 1)` or `(2, 1)`. So the ends are glued by the rotation
itself, rather than by the identity or by the inverse rotation. -/
theorem mappingTorus_finRotate_mk_zero_eq_iff (j : Fin 3) :
    (Quot.mk _ (0, 0) :
      (Equiv.toHomeomorphOfDiscrete (finRotate 3)).MappingTorus) = Quot.mk _ (j, 1) ↔
        j = 1 := by
  exact mappingTorus_mk_zero_eq_mk_one_iff _ _ j

/-- `M_g` fibres over the circle `ℝ / ℤ` with fibre `S`. The projection is the continuous map
induced by the height `(a, r) ↦ r` modulo `1`, and each point lying over the class of `r` can be
written as `(a, r)` for one and only one `a`. -/
theorem mappingTorus_fibration :
    ∃ height : C(g.MappingTorus, AddCircle (1 : ℝ)), (∀ a r,
      height (Quot.mk _ (a, r)) = ((r : ℝ) : AddCircle (1 : ℝ))) ∧
        ∀ (r : unitInterval) (z : g.MappingTorus),
          height z = ((r : ℝ) : AddCircle (1 : ℝ)) → ∃! a, z = Quot.mk _ (a, r) := by
  -- no two points at the same height are glued
  have fibre_inj : ∀ (r : unitInterval) (a b : S),
      (Quot.mk _ (a, r) : g.MappingTorus) = Quot.mk _ (b, r) → a = b := by
    intro r a b same
    obtain e | ⟨lo, hi, -⟩ | ⟨lo, hi, -⟩ := (mappingTorus_mk_eq_mk_iff g _ _).1 same
    · exact (Prod.mk.inj e).1
    all_goals exact absurd (lo.symm.trans hi) zero_ne_one
  let lvl (c : S × unitInterval) : AddCircle (1 : ℝ) := ((c.2 : ℝ) : AddCircle (1 : ℝ))
  have lvl_glue : ∀ c d : S × unitInterval,
      Homeomorph.MappingTorus.Rel g c d → lvl c = lvl d := by
    rintro c d ⟨lo, hi, -⟩
    have wrap := AddCircle.coe_period (1 : ℝ)
    change ((c.2 : ℝ) : AddCircle (1 : ℝ)) = ((d.2 : ℝ) : AddCircle (1 : ℝ))
    rw [lo, hi]
    norm_num
    exact wrap.symm
  have lvl_cont : Continuous lvl := by
    have real_cont : Continuous fun c : S × unitInterval => (c.2 : ℝ) := by fun_prop
    have circle_cont := (AddCircle.continuous_mk' (1 : ℝ)).comp real_cont
    exact circle_cont
  refine ⟨{ toFun := Quot.lift lvl lvl_glue
            continuous_toFun := continuous_quot_lift lvl_glue lvl_cont },
    fun _ _ => rfl, ?_⟩
  rintro r ⟨⟨b, q⟩⟩ hz
  suffices found : ∃ a : S, (Quot.mk _ (b, q) : g.MappingTorus) = Quot.mk _ (a, r) by
    obtain ⟨a, ha⟩ := found
    exact ⟨a, ha, fun a' ha' => fibre_inj r a' a (ha'.symm.trans ha)⟩
  -- the heights `q` and `r` differ by an integer `n`
  have diff : (((r : ℝ) - (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact hz.symm
  rw [AddCircle.coe_eq_zero_iff] at diff
  obtain ⟨n, hn⟩ := diff
  have shift : (r : ℝ) - (q : ℝ) = (n : ℝ) := hn.symm.trans (by simp)
  have q_lo : (0 : ℝ) ≤ q := q.2.1
  have q_hi : (q : ℝ) ≤ 1 := q.2.2
  have r_lo : (0 : ℝ) ≤ r := r.2.1
  have r_hi : (r : ℝ) ≤ 1 := r.2.2
  have n_hi : n ≤ 1 := by exact_mod_cast (show (n : ℝ) ≤ 1 by linarith)
  have n_lo : -1 ≤ n := by exact_mod_cast (show (-1 : ℝ) ≤ n by linarith)
  obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  · push_cast at shift
    have q_top : q = 1 := Subtype.ext (show (q : ℝ) = 1 by linarith)
    have r_bot : r = 0 := Subtype.ext (show (r : ℝ) = 0 by linarith)
    exact ⟨g.symm b, (mappingTorus_mk_eq_mk_iff g _ _).2
      (Or.inr (Or.inr ⟨r_bot, q_top, (g.apply_symm_apply b).symm⟩))⟩
  · push_cast at shift
    have level : q = r := Subtype.ext (show (q : ℝ) = r by linarith)
    exact ⟨b, (mappingTorus_mk_eq_mk_iff g _ _).2 (Or.inl (congrArg (Prod.mk b) level))⟩
  · push_cast at shift
    have q_bot : q = 0 := Subtype.ext (show (q : ℝ) = 0 by linarith)
    have r_top : r = 1 := Subtype.ext (show (r : ℝ) = 1 by linarith)
    exact ⟨g b, (mappingTorus_mk_eq_mk_iff g _ _).2
      (Or.inr (Or.inl ⟨q_bot, r_top, rfl⟩))⟩

end MappingTorusMore

section TorusBundle

open Surface Manifold

/-- A matrix `M` of `SL(2, ℤ)` acts on the torus `ℝ² / ℤ²` by `[w] ↦ [M w]`; this is that
action as a homeomorphism. -/
def torusLinear (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    FlatTorus 2 ≃ₜ FlatTorus 2 :=
  ((flatSL M :
    diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) : FlatTorus 2 ≃ₜ FlatTorus 2)

/-- The torus bundle `M_τ` of the source, where `τ` in `SL(2, ℤ)` acts linearly on `ℝ² / ℤ²`: its
gluing makes `([w], 0)` equal to `([τ w], 1)`. -/
theorem torusBundle_mk_zero
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (w : EuclideanSpace ℝ (Fin 2)) :
    (Quot.mk _ (FlatTorus.proj w, 0) :
      (torusLinear M).MappingTorus) = Quot.mk _ (FlatTorus.proj
        !₂[M.1 0 0 * w 0 + M.1 0 1 * w 1, M.1 1 0 * w 0 + M.1 1 1 * w 1], 1) := by
  refine Iff.mpr (mappingTorus_mk_zero_eq_mk_one_iff (torusLinear M) _ _) ?_
  exact Eq.symm (flatSL_proj M w)

/-- A check that the shear `(1 1; 0 1)` really enters the gluing of its torus bundle: the point
`([0, 1/2], 0)` coincides with `([1/2, 1/2], 1)`, whereas gluing by the identity would have made it
coincide with `([0, 1/2], 1)`, which it does not. -/
theorem torusBundle_twist_ne :
    (Quot.mk _ (FlatTorus.proj !₂[0, 1 / 2], 0) :
      (torusLinear Torus.twistMatrix).MappingTorus) = Quot.mk _
        (FlatTorus.proj !₂[1 / 2, 1 / 2], 1) ∧
    (Quot.mk _ (FlatTorus.proj !₂[0, 1 / 2], 0) :
      (torusLinear Torus.twistMatrix).MappingTorus) ≠ Quot.mk _
        (FlatTorus.proj !₂[0, 1 / 2], 1) := by
  have image :
      torusLinear Torus.twistMatrix (FlatTorus.proj !₂[0, 1 / 2]) = FlatTorus.proj
        !₂[1 / 2, 1 / 2] := by
    rw [torusLinear, flatSL_proj]
    congr 1
    ext j
    fin_cases j
    all_goals simp [Torus.twistMatrix]
  refine ⟨(mappingTorus_mk_zero_eq_mk_one_iff _ _ _).2 image.symm, fun glued => ?_⟩
  have fixed := (mappingTorus_mk_zero_eq_mk_one_iff _ _ _).1 glued
  rw [image, FlatTorus.proj_eq_proj_iff] at fixed
  -- one half would have to be an integer
  obtain ⟨k, hk⟩ := fixed 0
  have twice : (2 * (k : ℝ)) = 1 := by rw [← hk]; simp
  have parity : (2 * k : ℤ) = 1 := by exact_mod_cast twice
  omega

end TorusBundle

section LagrangianFilling

/-- The closed ball fills its boundary sphere. -/
theorem nonempty_lagrangianFilling_sphere :
    ∃ L, Nonempty (LagrangianFilling {x : Manifold.ClosedBall 3 | ‖x.val‖ = 1} L) :=
  ⟨_, ⟨{ carrier := Manifold.ClosedBall 3
         j := ⟨Subtype.val, continuous_subtype_val⟩
         isClosedEmbedding_j := (isClosed_eq (continuous_norm.comp
          Manifold.ClosedBall.continuous_val) continuous_const).isClosedEmbedding_subtypeVal
         range_j := Subtype.range_coe.trans Manifold.ClosedBall.boundary_eq.symm
         ker_eq := rfl }⟩⟩

/-- If no class dies in the filling, then `L` is zero. -/
theorem lagrangianFilling_eq_bot {Y : Type} [TopologicalSpace Y] {L : Submodule ℝ (realH1 Y)}
    (M : LagrangianFilling Y L)
    (h : Function.Injective (realH1Map M.j)) : L = ⊥ :=
  M.ker_eq.symm.trans (LinearMap.ker_eq_bot.2 h)

/-- A line is not compact, so it is not the boundary of a compact 3-manifold. -/
theorem isEmpty_lagrangianFilling_real (L : Submodule ℝ (realH1 ℝ)) :
    IsEmpty (LagrangianFilling ℝ L) :=
  ⟨fun M => not_compactSpace_iff.2 inferInstance M.isClosedEmbedding_j.compactSpace⟩

attribute [local instance] LagrangianFilling.chartedSpace

/-- The boundary of a filling is a copy of the surface that is filled. -/
theorem nonempty_homeomorph_boundary {Y : Type} [TopologicalSpace Y] {L : Submodule ℝ (realH1 Y)}
    (M : LagrangianFilling Y L) : Nonempty (Y ≃ₜ (𝓡∂ 3).boundary M.carrier) :=
  ⟨M.isClosedEmbedding_j.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr M.range_j)⟩

end LagrangianFilling

end SignatureCocycleSanity
end MappingClassGroup

end
