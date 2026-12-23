import Canon.Lemmas.Links3.Surface.BoundaryLetters
import Canon.Lemmas.Links3.Surface.DehnTwistBoundary
import Canon.Published3.Surface.DehnTwist
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Tests of the Dehn twists

The left Dehn twist along the boundary circle of a surface acts on the fundamental group as the
twist about the boundary word. A Dehn twist is a mapping class, it fixes its curve, and it acts
trivially on the homology exactly when its curve is null homologous. In genus one the twists about
the two generators satisfy the braid relation, the sixth power of their product is the twist about
the boundary circle, and the inverse of a twist is not a twist.
-/

namespace Published3.DehnTwistSanity

open BoundaryAut StableMappingClass commutatorElement Set
open FreeGroup (of)
open Multiplicative (toAdd)
open scoped Manifold ContDiff

variable {g : ℕ} {c : FreeGroup (Fin g × Fin 2)} {s t f : MulAut (FreeGroup (Fin g × Fin 2))}

/-- A Dehn twist fixes the boundary word. -/
theorem mem (h : IsDehnTwist c t) : t ∈ BoundaryAut g := by
  obtain ⟨f, hf, d, -, h⟩ := h
  have hf' : f (FreeGroup.mk (FlatConnection.surfaceWord g)) = _ := hf
  suffices h : t (f (FreeGroup.mk (FlatConnection.surfaceWord g))) =
      f (FreeGroup.mk (FlatConnection.surfaceWord g)) by
    rwa [hf'] at h
  rcases h with ⟨k, rfl, h⟩ | ⟨m, hd, h⟩
  · have h1 := map_surfaceWord (t.toMonoidHom.comp f.toMonoidHom)
    refine h1.trans (Eq.trans ?_ (map_surfaceWord f.toMonoidHom).symm)
    refine congrArg (fun l => (List.ofFn l).prod) (funext fun i => ?_)
    change ⁅t (f _), t (f _)⁆ = ⁅f _, f _⁆
    rw [h (i, 1), if_neg (by simp), h (i, 0)]
    split_ifs with hi
    · obtain rfl : i = k := congrArg Prod.fst hi
      rw [map_mul, commutatorElement_def, commutatorElement_def]
      group
    · rfl
  · have h1 := FreeGroup.map_mk_congr (t.toMonoidHom.comp f.toMonoidHom)
      ((MulAut.conj (f d)).toMonoidHom.comp f.toMonoidHom) _ fun x hx => (h x.1).trans <| by
        rw [if_pos ((letters g m).1 x hx), map_mul, map_mul, map_inv]
        rfl
    have h2 := FreeGroup.map_mk_congr (t.toMonoidHom.comp f.toMonoidHom) f.toMonoidHom _
      fun x hx => (h x.1).trans <| by
        rw [if_neg (not_lt.2 ((letters g m).2 x hx))]
        rfl
    rw [← List.take_append_drop (4 * m) (FlatConnection.surfaceWord g), ← FreeGroup.mul_mk,
      map_mul, map_mul]
    refine congrArg₂ _ (h1.trans ?_) h2
    rw [← hd]
    exact mul_inv_cancel_right _ _

/-- The conjugate of a Dehn twist by a mapping class `f` is the Dehn twist about the image of the
curve under `f`. -/
theorem conj (h : IsDehnTwist c t) (hf : f ∈ BoundaryAut g) :
    IsDehnTwist (f c) (f * t * f⁻¹) := by
  obtain ⟨f', hf', d, hd, h⟩ := h
  refine ⟨f * f', mul_mem hf hf', d, hd.imp f.toMonoidHom.map_isConj fun h => ?_, ?_⟩
  · rw [← map_inv]
    exact f.toMonoidHom.map_isConj h
  · have h1 (x) : (f * t * f⁻¹) ((f * f') x) = f (t (f' x)) := by
      simp only [MulAut.mul_apply, MulAut.inv_apply_self]
    simp only [h1]
    exact h.imp (fun ⟨k, hk, h⟩ => ⟨k, hk, fun x => congrArg f (h x)⟩)
      fun ⟨k, hd, h⟩ => ⟨k, hd, fun x => congrArg f (h x)⟩

/-- If `t` is the Dehn twist about `c` and the mapping class `s` satisfies the braid relation with
`t`, then `s` is the Dehn twist about the curve `t (s c)`. -/
theorem of_braid (h : IsDehnTwist c t) (hs : s ∈ BoundaryAut g)
    (hst : t * s * t = s * t * s) : IsDehnTwist (t (s c)) s := by
  have h1 := conj h (mul_mem (mem h) hs)
  rwa [hst, mul_assoc s t s, mul_inv_cancel_right] at h1

theorem isConj_inv {G : Type*} [Group G] {x y : G} (h : IsConj x y) : IsConj x⁻¹ y⁻¹ := by
  obtain ⟨z, rfl⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨z, by rw [conj_inv]⟩

/-- The twist depends neither on the direction of the curve nor on its base point. -/
theorem curve (h : IsDehnTwist c t) (x : FreeGroup (Fin g × Fin 2)) :
    IsDehnTwist c⁻¹ t ∧ IsDehnTwist (x * c * x⁻¹) t := by
  obtain ⟨f, hf, d, hc, h⟩ := h
  have h1 : IsConj (x * c * x⁻¹) c := (isConj_iff.2 ⟨x, rfl⟩).symm
  exact ⟨⟨f, hf, d, hc.symm.imp id fun h => by rwa [inv_inv], h⟩,
    f, hf, d, hc.imp h1.trans (isConj_inv h1).trans, h⟩

/-- A Dehn twist fixes its curve. -/
theorem isConj_apply (h : IsDehnTwist c t) : IsConj (t c) c := by
  obtain ⟨f, -, d, hc, h⟩ := h
  have h1 : t (f d) = f d := by
    rcases h with ⟨k, rfl, h⟩ | ⟨m, hd, h⟩
    · rw [h, if_neg (by simp)]
    · have h1 := FreeGroup.map_mk_congr (t.toMonoidHom.comp f.toMonoidHom)
        ((MulAut.conj (f d)).toMonoidHom.comp f.toMonoidHom) _ fun x hx => (h x.1).trans <| by
          rw [if_pos ((letters g m).1 x hx), map_mul, map_mul, map_inv]
          rfl
      rw [← hd] at h1
      exact h1.trans (mul_inv_cancel_right _ _)
  have h2 {x} (hx : IsConj x (f d)) : IsConj (t x) x :=
    (h1 ▸ t.toMonoidHom.map_isConj hx : IsConj (t x) (f d)).trans hx.symm
  rcases hc with hc | hc
  · exact h2 hc
  · simpa using isConj_inv (h2 hc)

/-- Conjugation by the boundary word is the twist about the boundary circle. -/
theorem boundary : IsDehnTwist (FreeGroup.mk (FlatConnection.surfaceWord g))
    (MulAut.conj (FreeGroup.mk (FlatConnection.surfaceWord g))) := by
  refine ⟨1, one_mem _, _, .inl (.refl _), .inr ⟨g, ?_, fun x => ?_⟩⟩
  · rw [List.take_of_length_le (by simp [FlatConnection.surfaceWord, mul_comm])]
    rfl
  · rw [if_pos x.1.2]
    rfl

/-- The left Dehn twist along the boundary circle of a surface acts on the fundamental group as the
twist about the boundary word, if this word runs like the bottom circle of an oriented collar. -/
theorem boundaryAction {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (hc : IsPreconnected ((𝓡∂ 2).boundary S))
    {t : Surface.Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S) :
    ∃ (b : Circle × Icc (0 : ℝ) 1 → S) (hb : Topology.IsEmbedding b) (hbx : b (1, ⊥) = x),
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b ∧
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b ∧
      range (bottomCircle hb.continuous) = (𝓡∂ 2).boundary S ∧
      ∀ (g : ℕ) (μ : FundamentalGroup S x ≃* FreeGroup (Fin g × Fin 2)),
        μ (bottomClass hb.continuous hbx) = FreeGroup.mk (FlatConnection.surfaceWord g) →
          IsDehnTwist (FreeGroup.mk (FlatConnection.surfaceWord g))
            (MulAut.congr μ (StableMappingClass.boundaryAction hx t)) :=
  exists_isDehnTwist_boundaryAction hc ht hx

/-- The twist about a curve that bounds a disc is the identity. -/
theorem disc : IsDehnTwist (1 : FreeGroup (Fin g × Fin 2)) t ↔ t = 1 := by
  constructor
  · rintro ⟨f, -, d, hc, h⟩
    have hd : d = 1 := f.injective (by simpa [eq_comm] using hc)
    rcases h with ⟨k, hk, -⟩ | ⟨m, -, h⟩
    · exact absurd (hk.symm.trans hd) (FreeGroup.of_ne_one _)
    · have h1 : t.toMonoidHom.comp f.toMonoidHom = f.toMonoidHom :=
        FreeGroup.ext_hom _ _ fun x => (h x).trans (by simp [hd])
      exact MulEquiv.ext fun x => by simpa using DFunLike.congr_fun h1 (f⁻¹ x)
  · rintro rfl
    exact ⟨1, one_mem _, 1, .inl (by simp), .inr ⟨0, rfl, fun x => by simp⟩⟩

theorem of_take (h : ℕ) :
    Abelianization.of (FreeGroup.mk ((FlatConnection.surfaceWord g).take (4 * h))) = 1 := by
  have hf (i : Fin g) : [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false),
    ((i, 1), false)].length = 4 := rfl
  rw [FlatConnection.surfaceWord, (List.splitAt_flatMap hf _ h).1]
  induction (List.finRange g).take h with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, ← FreeGroup.mul_mk, map_mul, ih, mul_one]
    exact (map_commutatorElement Abelianization.of (of (i, 0)) (of (i, 1))).trans
      (commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _))

/-- A Dehn twist acts trivially on the homology if and only if its curve is null homologous, which
means that the curve separates the surface. -/
theorem mem_torelli (h : IsDehnTwist c t) : t ∈ torelli g ↔ Abelianization.of c = 1 := by
  have ht := mem h
  obtain ⟨f, -, d, hc, h⟩ := h
  have hc : Abelianization.of c = 1 ↔ Abelianization.of (f d) = 1 := by
    rcases hc with hc | hc <;> have h1 := isConj_iff_eq.1 (Abelianization.of.map_isConj hc)
    · rw [h1]
    · rw [← h1, map_inv, inv_eq_one]
  rw [hc]
  constructor
  · intro h1
    rcases h with ⟨k, rfl, h⟩ | ⟨m, rfl, h⟩
    · have h2 := h1.2 (f (of (k, 0)))
      rwa [h, if_pos rfl, map_mul, map_mul, mul_eq_left] at h2
    · rw [← MulEquiv.coe_toMonoidHom, ← Abelianization.map_of, of_take, map_one]
  · refine fun hd => ⟨ht, fun x => ?_⟩
    have h1 : (Abelianization.of.comp t.toMonoidHom).comp f.toMonoidHom =
        Abelianization.of.comp f.toMonoidHom := by
      refine FreeGroup.ext_hom _ _ fun x => ?_
      change Abelianization.of (t (f (of x))) = Abelianization.of (f (of x))
      rcases h with ⟨k, rfl, h⟩ | ⟨m, -, h⟩ <;> rw [h] <;> split_ifs with hx
      · rw [map_mul, map_mul, hd, mul_one, hx]
      · rfl
      · rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hd]
        simp
      · rfl
    simpa using DFunLike.congr_fun h1 (f⁻¹ x)

/-- In genus one, the twist `a ↦ a b` about `b`. -/
def twistB : BoundaryAut 1 :=
  ofImages (fun x => if x.2 = 0 then of x * of (0, 1) else of x)
    (fun x => if x.2 = 0 then of x * (of (0, 1))⁻¹ else of x) (by decide) (by decide) (by decide)

/-- In genus one, the twist `b ↦ b a⁻¹` about `a`. -/
def twistA : BoundaryAut 1 :=
  ofImages (fun x => if x.2 = 0 then of x else of x * (of (0, 0))⁻¹)
    (fun x => if x.2 = 0 then of x else of x * of (0, 0)) (by decide) (by decide) (by decide)

theorem isDehnTwist_twistB : IsDehnTwist (of (0, 1)) twistB.1 :=
  ⟨1, one_mem _, _, .inl (.refl _), .inl ⟨0, rfl, by decide⟩⟩

/-- The two twists satisfy the braid relation. -/
theorem braid : twistB.1 * twistA.1 * twistB.1 = twistA.1 * twistB.1 * twistA.1 := by
  have h : ∀ x, (twistB.1 * twistA.1 * twistB.1) (of x) =
      (twistA.1 * twistB.1 * twistA.1) (of x) := by
    decide
  exact MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ h)

theorem isDehnTwist_twistA : IsDehnTwist (of (0, 0)) twistA.1 := by
  have h := (curve (of_braid isDehnTwist_twistB twistA.2 braid) 1).1
  have h1 : (twistB.1 (twistA.1 (of (0, 1))))⁻¹ = of (0, 0) := by decide
  rwa [h1] at h

set_option maxRecDepth 20000 in
/-- The twists about the two generators and about the boundary circle turn to the same side. -/
theorem chain : IsDehnTwist (FreeGroup.mk (FlatConnection.surfaceWord 1))
    ((twistA.1 * twistB.1) ^ 6) := by
  have h : ∀ x, ((twistA.1 * twistB.1) ^ 6) (of x) =
      MulAut.conj (FreeGroup.mk (FlatConnection.surfaceWord 1)) (of x) := by
    decide
  rw [MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ h)]
  exact boundary

/-- The inverse `a ↦ a b⁻¹` of the twist about `b` is not a twist about `b`. -/
theorem not_isDehnTwist_inv : ¬ IsDehnTwist (of (0, 1)) twistB.1⁻¹ := by
  rintro ⟨f, hf, d, hd, h⟩
  have h1 (x : Fin 1 × Fin 2) : toAdd (exponent x (f d)) = toAdd (exponent x (of (0, 1))) ∨
      toAdd (exponent x (f d)) = -toAdd (exponent x (of (0, 1))) := by
    rcases hd with hd | hd <;> have h2 := isConj_iff_eq.1 ((exponent x).map_isConj hd)
    · exact .inl (congrArg toAdd h2.symm)
    · exact .inr (by rw [← h2, map_inv, toAdd_inv])
  rcases h with ⟨k, rfl, h⟩ | ⟨m, rfl, -⟩
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    have h2 : (exponent (0, 1)).comp twistB.1⁻¹.toMonoidHom = exponent (0, 1) / exponent (0, 0) :=
      FreeGroup.ext_hom _ _ (by decide)
    have h3 := congrArg (fun x => toAdd (exponent (0, 1) x)) (h (0, 0))
    have h4 := congrArg toAdd (DFunLike.congr_fun h2 (f (of (0, 0))))
    have h5 : toAdd (exponent (0, 0) (f (of (0, 1)))) = 0 := by simpa [exponent] using h1 (0, 0)
    have h6 := h1 (0, 1)
    have h7 := det_eq_one hf
    rw [if_pos rfl, map_mul, map_mul, toAdd_mul] at h3
    rw [MonoidHom.div_apply, toAdd_div] at h4
    have h8 := h4.symm.trans h3
    have h9 : toAdd (exponent (0, 1) (of ((0 : Fin 1), (1 : Fin 2)))) = 1 := rfl
    rw [h9] at h6
    rw [h5] at h7
    rcases h6 with h6 | h6 <;> rw [h6] at h7 h8 <;> omega
  · have h2 := h1 (0, 1)
    have h3 := congrArg (Abelianization.lift ((exponent (0, 1)).comp f.toMonoidHom)) (of_take m)
    rw [Abelianization.lift_apply_of, map_one] at h3
    rw [show exponent (0, 1) (f _) = 1 from h3] at h2
    revert h2
    decide

end Published3.DehnTwistSanity
