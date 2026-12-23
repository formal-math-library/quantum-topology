import Canon.Lemmas.Bordism.Higher.Reparametrize
import Canon.Lemmas.Tangle.Higher.AffineFamily
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Isotopies of the space around a family of tangles

A family over an extended simplex of isotopies of the Euclidean space of positions gives, at its
end, a map of total spaces along which sets over the simplex are pulled back; it extends to a
diffeomorphism of the ambient space.

## Main definitions

* `TangleGeneral.Generation.AmbientMove`: families of isotopies starting at the identity.
* `TangleGeneral.Generation.AmbientMove.pullback`: the map of total spaces.
* `TangleGeneral.Generation.AmbientMove.spatial`: restriction along a map of vertices.
-/

open scoped ContDiff

noncomputable section

namespace TangleGeneral.Generation

open HigherBord

/-- The coordinates of a position: those outside the boxes and those along the boxes. -/
def positionCoords (r d : ℕ) :
    EuclideanSpace ℝ (Fin r ⊕ Fin d) ≃L[ℝ] (Fin r → ℝ) × (Fin d → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (fun i => v (Sum.inl i), fun j => v (Sum.inr j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => WithLp.toLp 2 (Sum.elim p.1 p.2)
      left_inv := fun v => by ext (i | j) <;> rfl
      right_inv := fun _ => rfl }

/-- A family over an extended simplex of isotopies of the space of positions, starting at the
identity. -/
@[ext]
structure AmbientMove (r d l : ℕ) where
  /-- The diffeomorphism at each parameter and stage. -/
  toFun : ExtSimplex l → ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin d) →
    EuclideanSpace ℝ (Fin r ⊕ Fin d)
  /-- The inverse diffeomorphism. -/
  invFun : ExtSimplex l → ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin d) →
    EuclideanSpace ℝ (Fin r ⊕ Fin d)
  /-- Smoothness in parameter, stage and position together. -/
  smooth : ∃ G : (Fin (l + 1) → ℝ) × ℝ × EuclideanSpace ℝ (Fin r ⊕ Fin d) →
      EuclideanSpace ℝ (Fin r ⊕ Fin d),
    ContDiff ℝ ∞ G ∧ ∀ (s : ExtSimplex l) t v, G (s.1, t, v) = toFun s t v
  /-- Smoothness of the inverse. -/
  smooth_inv : ∃ G : (Fin (l + 1) → ℝ) × ℝ × EuclideanSpace ℝ (Fin r ⊕ Fin d) →
      EuclideanSpace ℝ (Fin r ⊕ Fin d),
    ContDiff ℝ ∞ G ∧ ∀ (s : ExtSimplex l) t v, G (s.1, t, v) = invFun s t v
  /-- The inverse undoes the move. -/
  left_inv : ∀ s t v, invFun s t (toFun s t v) = v
  /-- The move undoes the inverse. -/
  right_inv : ∀ s t v, toFun s t (invFun s t v) = v
  /-- At the stage zero nothing moves. -/
  map_zero : ∀ s v, toFun s 0 v = v

namespace AmbientMove

variable {r d l m : ℕ} (φ : AmbientMove r d l)

/-- An isotopy extends to the whole space of simplex coordinates without taking other values. -/
theorem exists_extension :
    ∃ G H : (Fin (l + 1) → ℝ) × ℝ × EuclideanSpace ℝ (Fin r ⊕ Fin d) →
        EuclideanSpace ℝ (Fin r ⊕ Fin d),
      ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ H ∧
      (∀ (s : ExtSimplex l) t v, G (s.1, t, v) = φ.toFun s t v) ∧
      (∀ y t v, H (y, t, G (y, t, v)) = v) ∧ ∀ y t v, G (y, t, H (y, t, v)) = v := by
  obtain ⟨G, hG, hGφ⟩ := φ.smooth
  obtain ⟨H, hH, hHφ⟩ := φ.smooth_inv
  have hid : ExtSimplex.IsSmooth (fun s : ExtSimplex l => s.1) := ⟨id, contDiff_id, fun _ => rfl⟩
  obtain ⟨π, hπ, hπs, hπr⟩ := hid.exists_extension_mem_range
  have h : ContDiff ℝ ∞ fun p : (Fin (l + 1) → ℝ) × ℝ × EuclideanSpace ℝ (Fin r ⊕ Fin d) =>
      (π p.1, p.2) := (hπ.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨fun p => G (π p.1, p.2), fun p => H (π p.1, p.2), hG.comp h, hH.comp h,
    fun s t v => by simp [hπs, hGφ], fun y t v => ?_, fun y t v => ?_⟩ <;>
  · obtain ⟨s, hs⟩ := hπr y
    simp [hs, hGφ, hHφ, φ.left_inv, φ.right_inv]

/-- The isotopy is continuous in parameter, stage and position together. -/
theorem continuous_toFun :
    Continuous fun p : ExtSimplex l × ℝ × EuclideanSpace ℝ (Fin r ⊕ Fin d) =>
      φ.toFun p.1 p.2.1 p.2.2 := by
  obtain ⟨G, hG, hGφ⟩ := φ.smooth
  exact (hG.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    continuous_snd)).congr fun p => hGφ p.1 p.2.1 p.2.2

/-- The map of total spaces along which an isotopy at the stage one pulls families back. -/
def pullback (x : Total r d l) : Total r d l :=
  ((positionCoords r d (φ.toFun x.2.2 1 ((positionCoords r d).symm (x.1, x.2.1)))).1,
    (positionCoords r d (φ.toFun x.2.2 1 ((positionCoords r d).symm (x.1, x.2.1)))).2, x.2.2)

/-- The pullback is continuous. -/
theorem continuous_pullback : Continuous φ.pullback := by
  have h : Continuous fun x : Total r d l =>
      positionCoords r d (φ.toFun x.2.2 1 ((positionCoords r d).symm (x.1, x.2.1))) :=
    (positionCoords r d).continuous.comp <| φ.continuous_toFun.comp
      ((continuous_snd.comp continuous_snd).prodMk (continuous_const.prodMk
        ((positionCoords r d).symm.continuous.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))))
  exact h.fst.prodMk (h.snd.prodMk (continuous_snd.comp continuous_snd))

/-- The pullback extends to a diffeomorphism of the ambient space which fixes the simplex
coordinates. -/
theorem exists_ambient :
    ∃ Ψ Φ : Ambient r d l → Ambient r d l, ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Φ ∧
      (∀ e, Ψ (Φ e) = e) ∧ (∀ e, Φ (Ψ e) = e) ∧ (∀ e, (Ψ e).2.2 = e.2.2) ∧
      (∀ x : Total r d l, Ψ x.toAmbient = (φ.pullback x).toAmbient) ∧
      ∀ M : Set (Total r d l),
        Total.toAmbient '' (φ.pullback ⁻¹' M) = Ψ ⁻¹' (Total.toAmbient '' M) := by
  obtain ⟨G, H, hG, hH, hGφ, hHG, hGH⟩ := φ.exists_extension
  let e := positionCoords r d
  let lift (F : (Fin (l + 1) → ℝ) × ℝ × EuclideanSpace ℝ (Fin r ⊕ Fin d) →
      EuclideanSpace ℝ (Fin r ⊕ Fin d)) (z : Ambient r d l) : Ambient r d l :=
    ((e (F (z.2.2, 1, e.symm (z.1, z.2.1)))).1, (e (F (z.2.2, 1, e.symm (z.1, z.2.1)))).2, z.2.2)
  have hlift : ∀ F, ContDiff ℝ ∞ F → ContDiff ℝ ∞ (lift F) := fun F hF => by
    have h : ContDiff ℝ ∞ fun z : Ambient r d l => e (F (z.2.2, 1, e.symm (z.1, z.2.1))) :=
      e.contDiff.comp (hF.comp ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_const.prodMk
        (e.symm.contDiff.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))))
    exact h.fst.prodMk (h.snd.prodMk (contDiff_snd.comp contDiff_snd))
  have hinv : ∀ F F', (∀ y t v, F (y, t, F' (y, t, v)) = v) → ∀ z, lift F (lift F' z) = z :=
    fun F F' h z => by simp [lift, h]
  have hΨ : ∀ x : Total r d l, lift G x.toAmbient = (φ.pullback x).toAmbient := fun x => by
    simp only [lift, pullback, Total.toAmbient, hGφ]
    rfl
  refine ⟨lift G, lift H, hlift G hG, hlift H hH, hinv G H hGH, hinv H G hHG, fun _ => rfl, hΨ,
    fun M => Set.ext fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, (hΨ x).symm⟩
  · rintro ⟨y, hy, hye⟩
    have hs : y.2.2.1 = z.2.2 := congrArg (fun w : Ambient r d l => w.2.2) hye
    have hx : Total.toAmbient (z.1, z.2.1, y.2.2) = z := Prod.ext rfl (Prod.ext rfl hs)
    refine ⟨(z.1, z.2.1, y.2.2), ?_, hx⟩
    have h := (hΨ (z.1, z.2.1, y.2.2)).symm.trans ((congrArg (lift G) hx).trans hye.symm)
    change φ.pullback (z.1, z.2.1, y.2.2) ∈ M
    convert hy using 1
    refine Prod.ext (congrArg Prod.fst h :) (Prod.ext ?_ rfl)
    exact (congrArg (fun w : Ambient r d l => w.2.1) h :)

/-- Restriction of an isotopy along a map of vertex sets. -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) : AmbientMove r d m where
  toFun s := φ.toFun (ExtSimplex.map f s)
  invFun s := φ.invFun (ExtSimplex.map f s)
  smooth := by
    obtain ⟨G, hG, hGφ⟩ := φ.smooth
    exact ⟨fun p => G (ExtSimplex.pushforward f p.1, p.2),
      hG.comp (((ExtSimplex.pushforward f).contDiff.comp contDiff_fst).prodMk contDiff_snd),
      fun s => hGφ (ExtSimplex.map f s)⟩
  smooth_inv := by
    obtain ⟨G, hG, hGφ⟩ := φ.smooth_inv
    exact ⟨fun p => G (ExtSimplex.pushforward f p.1, p.2),
      hG.comp (((ExtSimplex.pushforward f).contDiff.comp contDiff_fst).prodMk contDiff_snd),
      fun s => hGφ (ExtSimplex.map f s)⟩
  left_inv _ := φ.left_inv _
  right_inv _ := φ.right_inv _
  map_zero _ := φ.map_zero _

end AmbientMove

end TangleGeneral.Generation
