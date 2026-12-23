import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerGluing
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# The Euler characteristic of a space with a disc attached

A closed disc that meets the rest of a space in a part of its rim changes the Euler
characteristic by one less that of the part, when the part is a deformation retract of an open
set of the rim.

## Main results

* `exists_homotopyEquiv_of_part`: a closed set to which a complementary closed part retracts.
* `HasEulerChar.of_disc`.
-/

noncomputable section

open Set Function Topology
open scoped ContinuousMap unitInterval

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- When a closed part of a space shrinks into a closed set, fixing what it has in common with
it, and the two cover the space, the set is homotopy equivalent to the space. -/
theorem exists_homotopyEquiv_of_part {A P : Set X} (hA : IsClosed A) (hP : IsClosed P)
    (hcover : A ∪ P = univ) (G : C(I × P, P)) (h0 : ∀ x, G (0, x) = x)
    (h1 : ∀ x, (G (1, x) : X) ∈ A) (hfix : ∀ s (x : P), (x : X) ∈ A → G (s, x) = x) :
    Nonempty (A ≃ₕ X) := by
  classical
  have hmem : ∀ {x : X}, x ∉ A → x ∈ P := fun {x} hx ↦
    (hcover.symm ▸ mem_univ x : x ∈ A ∪ P).resolve_left hx
  let g : I × X → X := fun q ↦ if h : q.2 ∈ A then q.2 else G (q.1, ⟨q.2, hmem h⟩)
  have hgA : ∀ q : I × X, q.2 ∈ A → g q = q.2 := fun q h ↦ dif_pos h
  have hgP : ∀ (s : I) (x : X) (h : x ∈ P), g (s, x) = G (s, ⟨x, h⟩) := fun s x h ↦ by
    by_cases hx : x ∈ A
    · rw [hgA (s, x) hx, hfix s ⟨x, h⟩ hx]
    · exact dif_neg hx
  have hcont : Continuous g := by
    have hu : ({q : I × X | q.2 ∈ A} ∪ {q | q.2 ∈ P}) = univ :=
      eq_univ_of_forall fun q ↦ (hcover.symm ▸ mem_univ q.2 : q.2 ∈ A ∪ P)
    rw [← continuousOn_univ, ← hu]
    refine (continuousOn_snd.congr hgA).union_of_isClosed ?_ (hA.preimage continuous_snd)
      (hP.preimage continuous_snd)
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_subtype_val.comp G.continuous).comp
      (((continuous_fst.comp continuous_subtype_val).prodMk
        (((continuous_snd.comp continuous_subtype_val)).subtype_mk fun q ↦ q.2)))).congr
      fun q ↦ (hgP q.1.1 q.1.2 q.2).symm
  obtain ⟨e⟩ := exists_homotopyEquiv_of_shrink (subset_univ A)
    ⟨fun q ↦ ⟨g (q.1, q.2.1), mem_univ _⟩, (hcont.comp (by fun_prop)).subtype_mk _⟩
    (fun x ↦ Subtype.ext (by
      by_cases hx : (x : X) ∈ A
      · exact hgA _ hx
      · exact (hgP 0 x (hmem hx)).trans (congrArg Subtype.val (h0 _))))
    (fun x ↦ by
      by_cases hx : (x : X) ∈ A
      · show g (1, x.1) ∈ A
        rwa [hgA (1, x.1) hx]
      · show g (1, x.1) ∈ A
        rw [hgP 1 x (hmem hx)]
        exact h1 _)
    fun x hx ↦ Subtype.ext (hgA (1, x) hx)
  exact ⟨e.trans (Homeomorph.Set.univ X).toHomotopyEquiv⟩

section Disc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial projection of a non-zero vector to the unit sphere. -/
def sphereDirection {T : Set E} (hT : ∀ y ∈ T, y ≠ 0) : C(T, Metric.sphere (0 : E) 1) where
  toFun y := ⟨‖(y : E)‖⁻¹ • (y : E),
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (hT _ y.2))⟩
  continuous_toFun := ((continuous_subtype_val.norm.inv₀ fun y ↦
    norm_ne_zero_iff.2 (hT _ y.2)).smul continuous_subtype_val).subtype_mk _

/-- The non-zero vectors of norm at most one in the directions of `N`. -/
def discCone (N : Set (Metric.sphere (0 : E) 1)) : Set E :=
  {y | ‖y‖ ≤ 1 ∧ y ≠ 0 ∧ ∃ z ∈ N, (z : E) = ‖y‖⁻¹ • y}

/-- Within the disc the cone over an open set is open. -/
theorem isOpen_discCone {N : Set (Metric.sphere (0 : E) 1)} (hN : IsOpen N) :
    IsOpen (Subtype.val ⁻¹' discCone N : Set (Metric.closedBall (0 : E) 1)) := by
  have hne : IsOpen {y : Metric.closedBall (0 : E) 1 | (y : E) ≠ 0} :=
    isOpen_ne.preimage continuous_subtype_val
  let π : {y : Metric.closedBall (0 : E) 1 | (y : E) ≠ 0} → Metric.sphere (0 : E) 1 := fun y ↦
    sphereDirection (T := {y : E | y ≠ 0}) (fun _ h ↦ h) ⟨y.1.1, y.2⟩
  convert hne.isOpenEmbedding_subtypeVal.isOpenMap _ (hN.preimage (f := π) ((map_continuous _).comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))) using 1
  ext y
  constructor
  · rintro ⟨-, hy, z, hz, hzy⟩
    refine ⟨⟨y, hy⟩, ?_, rfl⟩
    show π ⟨y, hy⟩ ∈ N
    rwa [← (Subtype.ext hzy : z = π ⟨y, hy⟩)]
  · rintro ⟨⟨y, hy⟩, hyN, rfl⟩
    exact ⟨mem_closedBall_zero_iff.1 y.2, hy, _, hyN, rfl⟩

variable {N J : Set (Metric.sphere (0 : E) 1)}

/-- The vector at height `r` in a direction of `N`. -/
theorem smul_mem_discCone {z : Metric.sphere (0 : E) 1} (hz : z ∈ N) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : r • (z : E) ∈ discCone N := by
  have hn : ‖r • (z : E)‖ = r := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 z.2, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  refine ⟨hn.trans_le hr1, fun h ↦ ?_, z, hz, ?_⟩
  · rw [h, norm_zero] at hn
    exact hr.ne hn
  · rw [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- The direction of a vector of the cone lies in the set it is a cone over. -/
theorem sphereDirection_mem (y : discCone N) :
    sphereDirection (T := discCone N) (fun _ h ↦ h.2.1) y ∈ N := by
  obtain ⟨z, hz, hzy⟩ := y.2.2.2
  rwa [← (Subtype.ext hzy : z = sphereDirection (T := discCone N) (fun _ h ↦ h.2.1) y)]

/-- The direction of a vector of the cone. -/
def discDirection (N : Set (Metric.sphere (0 : E) 1)) : C(discCone N, N) :=
  ⟨fun y ↦ ⟨sphereDirection (T := discCone N) (fun _ h ↦ h.2.1) y, sphereDirection_mem y⟩,
    (map_continuous _).subtype_mk _⟩

theorem smul_discDirection (y : discCone N) :
    ‖(y : E)‖ • ((discDirection N y : Metric.sphere (0 : E) 1) : E) = y :=
  smul_inv_smul₀ (norm_ne_zero_iff.2 y.2.2.1) (y : E)

variable {A : Set X} {f : Metric.closedBall (0 : E) 1 → X}

/-- A closed disc meeting the rest in a part of its rim that is a deformation retract of an open
set of the rim adds one less the Euler characteristic of the part. -/
theorem HasEulerChar.of_disc (hA : IsClosed A) (hf : IsClosedEmbedding f)
    (hcover : A ∪ range f = univ) (hN : IsOpen N)
    (hJ : ∀ y, f y ∈ A ↔ ∃ z ∈ J, (z : E) = y) (hJN : J ⊆ N) (H : C(I × N, N))
    (h0 : ∀ z, H (0, z) = z) (h1 : ∀ z, (H (1, z) : Metric.sphere (0 : E) 1) ∈ J)
    (hfix : ∀ s (z : N), (z : Metric.sphere (0 : E) 1) ∈ J → H (s, z) = z) {a c : ℤ}
    (ha : HasEulerChar A a) (hc : HasEulerChar J c) : HasEulerChar X (a + 1 - c) := by
  let C : Set (Metric.closedBall (0 : E) 1) := Subtype.val ⁻¹' discCone N
  let U := A ∪ f '' C
  let V := range f \ A
  have hJC : ∀ y, f y ∈ A → y ∈ C := fun y hy ↦ by
    obtain ⟨z, hz, hzy⟩ := (hJ y).1 hy
    show (y : E) ∈ discCone N
    rw [← hzy, ← one_smul ℝ (z : E)]
    exact smul_mem_discCone (hJN hz) one_pos le_rfl
  have hUc : Uᶜ = f '' Cᶜ := Set.ext fun x ↦ by
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := (hcover.symm ▸ mem_univ x : x ∈ A ∪ range f).resolve_left
        fun h ↦ hx (Or.inl h)
      exact ⟨y, fun hy ↦ hx (Or.inr (mem_image_of_mem f hy)), rfl⟩
    · rintro ⟨y, hy, rfl⟩ (h | h)
      · exact hy (hJC y h)
      · exact hy (hf.injective.mem_set_image.1 h)
  have hUo : IsOpen U := isClosed_compl_iff.1 <| hUc ▸
    hf.isClosedMap _ (isOpen_discCone hN).isClosed_compl
  have hVo : IsOpen V := by
    have : V = Aᶜ := Set.ext fun x ↦
      ⟨fun h ↦ h.2, fun h ↦ ⟨(hcover.symm ▸ mem_univ x : x ∈ A ∪ range f).resolve_left h, h⟩⟩
    exact this ▸ hA.isOpen_compl
  have hUV : U ∪ V = univ := eq_univ_of_forall fun x ↦ by
    by_cases hx : x ∈ A
    · exact Or.inl (Or.inl hx)
    · exact Or.inr ⟨(hcover.symm ▸ mem_univ x : x ∈ A ∪ range f).resolve_left hx, hx⟩
  -- the open set around the rest shrinks onto it
  have hUA : HasEulerChar U a := by
    let g : C → U := fun y ↦ ⟨f y, Or.inr (mem_image_of_mem f y.2)⟩
    have hg : IsEmbedding g := (hf.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict U _
    have hgr : range g = Subtype.val ⁻¹' range f := by
      ext x
      refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ ↦ ?_⟩
      obtain ⟨x, hx⟩ := x
      obtain rfl : f y = x := hy
      exact ⟨⟨y, hx.elim (hJC y) hf.injective.mem_set_image.1⟩, rfl⟩
    let eg := hg.toHomeomorph
    let G₀ : C(I × C, C) := ⟨fun q ↦ ⟨⟨((1 - (q.1 : ℝ)) * ‖(q.2.1 : E)‖ + q.1) •
        ((H (q.1, discDirection N ⟨q.2.1, q.2.2⟩) : Metric.sphere (0 : E) 1) : E), by
          rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 (H _).1.2,
            mul_one, Real.norm_eq_abs, abs_le]
          constructor <;>
            nlinarith [q.1.2.1, q.1.2.2, norm_nonneg (q.2.1 : E),
              mem_closedBall_zero_iff.1 q.2.1.2]⟩, by
          refine smul_mem_discCone (H _).2 ?_ ?_
          · rcases (q.1.2.1).lt_or_eq with h | h
            · nlinarith [q.1.2.2, norm_nonneg (q.2.1 : E)]
            · rw [← h, sub_zero, one_mul, add_zero]
              exact norm_pos_iff.2 q.2.2.2.1
          · nlinarith [q.1.2.1, q.1.2.2, mem_closedBall_zero_iff.1 q.2.1.2]⟩, by fun_prop⟩
    obtain ⟨e⟩ := exists_homotopyEquiv_of_part (A := (Subtype.val ⁻¹' A : Set U)) (P := range g)
      (hA.preimage continuous_subtype_val)
      (hgr ▸ hf.isClosed_range.preimage continuous_subtype_val)
      (by rw [hgr, ← preimage_union, hcover, preimage_univ])
      ⟨fun q ↦ eg (G₀ (q.1, eg.symm q.2)), by fun_prop⟩
      (fun x ↦ by
        obtain ⟨y, rfl⟩ := eg.surjective x
        show eg (G₀ (0, eg.symm (eg y))) = eg y
        rw [eg.symm_apply_apply]
        refine congrArg eg (Subtype.ext (Subtype.ext ?_))
        simpa [G₀, h0] using smul_discDirection (N := N) ⟨y.1, y.2⟩)
      (fun x ↦ by
        obtain ⟨y, rfl⟩ := eg.surjective x
        show f (G₀ (1, eg.symm (eg y))).1 ∈ A
        rw [eg.symm_apply_apply, hJ]
        exact ⟨_, h1 (discDirection N ⟨y.1, y.2⟩), by simp [G₀]⟩)
      (fun s x hx ↦ by
        obtain ⟨y, rfl⟩ := eg.surjective x
        show eg (G₀ (s, eg.symm (eg y))) = eg y
        rw [eg.symm_apply_apply]
        refine congrArg eg (Subtype.ext (Subtype.ext ?_))
        obtain ⟨z, hz, hzy⟩ := (hJ y.1).1 hx
        have hn : ‖(y.1 : E)‖ = 1 := by rw [← hzy]; exact mem_sphere_zero_iff_norm.1 z.2
        have hd : (discDirection N ⟨y.1, y.2⟩ : Metric.sphere (0 : E) 1) = z :=
          Subtype.ext (by simpa [hn, hzy] using smul_discDirection (N := N) ⟨y.1, y.2⟩)
        simp [G₀, hfix s (discDirection N ⟨y.1, y.2⟩) (hd ▸ hz), hd, hn, hzy])
    exact (ha.of_homeomorph (subsetHomeomorph subset_union_left)).of_homotopyEquiv e
  -- the disc without the common part is convex
  let Cv : Set E := Metric.closedBall 0 1 \ Subtype.val '' J
  let fV : Cv → V := fun y ↦ ⟨f ⟨y, y.2.1⟩, ⟨_, rfl⟩, fun h ↦ y.2.2 ((hJ _).1 h)⟩
  have hVc : HasEulerChar V 1 := by
    have hconv : Convex ℝ Cv := by
      intro x hx y hy p q hp hq hpq
      rcases eq_or_ne x y with rfl | hne
      · rwa [Convex.combo_self hpq]
      rcases hp.lt_or_eq with hp | rfl
      · rcases hq.lt_or_eq with hq | rfl
        · have hi := strictConvex_closedBall ℝ (0 : E) 1 hx.1 hy.1 hne hp hq hpq
          rw [interior_closedBall _ one_ne_zero] at hi
          refine ⟨Metric.ball_subset_closedBall hi, ?_⟩
          rintro ⟨z, -, hz⟩
          rw [← hz, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 z.2] at hi
          exact lt_irrefl _ hi
        · rw [add_zero] at hpq
          simpa [hpq] using hx
      · rw [zero_add] at hpq
        simpa [hpq] using hy
    have : ContractibleSpace Cv := hconv.contractibleSpace ⟨0, by simp, by
      rintro ⟨z, -, hz⟩
      exact ne_zero_of_mem_unit_sphere z hz⟩
    have he : IsEmbedding fV :=
      (hf.isEmbedding.comp (IsEmbedding.inclusion fun y (hy : y ∈ Cv) ↦ hy.1)).codRestrict V _
    have hs : range fV = univ := eq_univ_of_forall fun ⟨x, ⟨y, hy⟩, hxA⟩ ↦
      ⟨⟨y, y.2, fun h ↦ hxA (hy ▸ (hJ y).2 h)⟩, Subtype.ext hy⟩
    exact (hasEulerChar_of_contractible (X := Cv)).of_homeomorph
      (he.toHomeomorph.trans ((Homeomorph.setCongr hs).trans (Homeomorph.Set.univ V)))
  -- their intersection shrinks onto the common part
  have hI : HasEulerChar ↥(U ∩ V) c := by
    let T : Set E := discCone N \ Subtype.val '' J
    let fT : T → ↥(U ∩ V) := fun y ↦ ⟨f ⟨y, mem_closedBall_zero_iff.2 y.2.1.1⟩,
      Or.inr ⟨_, y.2.1, rfl⟩, ⟨_, rfl⟩, fun h ↦ y.2.2 ((hJ _).1 h)⟩
    have he : IsEmbedding fT := (hf.isEmbedding.comp (IsEmbedding.inclusion
      fun y (hy : y ∈ T) ↦ mem_closedBall_zero_iff.2 hy.1.1)).codRestrict (U ∩ V) _
    have hs : range fT = univ := eq_univ_of_forall fun ⟨x, hxU, ⟨y, hy⟩, hxA⟩ ↦ by
      subst hy
      exact ⟨⟨y, hf.injective.mem_set_image.1 (hxU.resolve_left hxA),
        fun h ↦ hxA ((hJ y).2 h)⟩, rfl⟩
    let p : C(T, J) := ⟨fun y ↦ ⟨(H (1, discDirection N ⟨y.1, y.2.1⟩)).1, h1 _⟩, by fun_prop⟩
    have hhalf : ∀ z : J, (1 / 2 : ℝ) • ((z : Metric.sphere (0 : E) 1) : E) ∈ T := fun z ↦ by
      refine ⟨smul_mem_discCone (hJN z.2) one_half_pos (by norm_num), ?_⟩
      rintro ⟨w, -, hw⟩
      have := congrArg (fun x : E ↦ ‖x‖) hw
      simp [norm_smul] at this
    let i : C(J, T) := ⟨fun z ↦ ⟨_, hhalf z⟩, by fun_prop⟩
    let e : T ≃ₕ J :=
      { toFun := p
        invFun := i
        left_inv := ⟨{
          toFun := fun q ↦ ⟨((1 - (σ q.1 : ℝ)) * ‖(q.2 : E)‖ + σ q.1 * (1 / 2)) •
            ((H (σ q.1, discDirection N ⟨q.2.1, q.2.2.1⟩) : Metric.sphere (0 : E) 1) : E), by
              set s := σ q.1
              have hy : 0 < ‖(q.2 : E)‖ := norm_pos_iff.2 q.2.2.1.2.1
              have hy1 : ‖(q.2 : E)‖ ≤ 1 := q.2.2.1.1
              refine ⟨smul_mem_discCone (H _).2 ?_
                (by nlinarith [s.2.1, s.2.2]), ?_⟩
              · rcases s.2.1.lt_or_eq with h | h
                · nlinarith [s.2.2]
                · rw [← h]; linarith
              rintro ⟨w, hw, hwq⟩
              rcases s.2.1.lt_or_eq with h | h
              · have := congrArg (fun x : E ↦ ‖x‖) hwq
                simp only [mem_sphere_zero_iff_norm.1 w.2, norm_smul,
                  mem_sphere_zero_iff_norm.1 (H _).1.2, mul_one, Real.norm_eq_abs] at this
                rw [abs_of_nonneg (by nlinarith [s.2.2])] at this
                nlinarith [s.2.2]
              · have hs : s = 0 := Subtype.ext h.symm
                rw [hs, h0] at hwq
                refine q.2.2.2 ⟨w, hw, hwq.trans ?_⟩
                simpa using smul_discDirection (N := N) ⟨q.2.1, q.2.2.1⟩⟩
          continuous_toFun := by fun_prop
          map_zero_left := fun y ↦ Subtype.ext (by simp [p, i])
          map_one_left := fun y ↦ Subtype.ext (by
            simpa [h0] using smul_discDirection (N := N) ⟨y.1, y.2.1⟩) }⟩
        right_inv := ⟨ContinuousMap.Homotopy.cast (.refl _) rfl (ContinuousMap.ext fun z ↦ by
          refine Subtype.ext ?_
          have hz : (discDirection N ⟨_, (hhalf z).1⟩ : Metric.sphere (0 : E) 1) = z.1 :=
            Subtype.ext (by simpa [norm_smul] using smul_discDirection (N := N) ⟨_, (hhalf z).1⟩)
          show (H (1, discDirection N ⟨_, (hhalf z).1⟩)).1 = (z : Metric.sphere (0 : E) 1)
          rw [hfix 1 _ (hz.symm ▸ z.2), hz])⟩ }
    exact (hc.of_homotopyEquiv e.symm).of_homeomorph
      (he.toHomeomorph.trans ((Homeomorph.setCongr hs).trans (Homeomorph.Set.univ _)))
  exact hUA.of_cover hUo hVo hUV hVc hI

end Disc

end Canon

end
