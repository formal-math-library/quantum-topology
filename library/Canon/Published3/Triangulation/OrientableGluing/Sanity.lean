/-
Tests for orientations of gluings of tetrahedra.
-/
import Canon.Published3.Triangulation.OrientableGluing
import Canon.Topology.PiecewiseLinear.PartialGluing.Sanity
import Canon.Topology.Triangulation.NormalPath
import Canon.Topology.Triangulation.OrderedGluing.Sanity
import Mathlib.Analysis.Convex.Side
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tests: orientable gluings of tetrahedra

* Tetrahedra placed in `ℝ³` so that matched faces coincide and the two tetrahedra lie on opposite
  sides of them are oriented by the signs of their determinants.
* For an ordered gluing the signs are those of `OrderedGluing.IsOrientation`.
* A second orientation differs from a given one by a sign that is constant across matched faces;
  the opposite signs always orient.
* Relabelling corners and renumbering tetrahedra keeps a gluing orientable.
* Equal signs orient a gluing whose faces are matched by odd bijections.  The doubled tetrahedron
  is oriented by opposite signs.  One tetrahedron with two faces glued by the exchange of two labels
  is orientable, and by a rotation of three labels it is not.
-/

namespace Published3.IsOrientableGluing.Sanity

variable {n : ℕ}

/-- The homogeneous coordinates of a point of `ℝ³`. -/
def hom (x : Fin 3 → ℝ) : Fin 4 → ℝ := Fin.cons 1 x

/-- The determinant of four points of `ℝ³`, six times the signed volume of their tetrahedron. -/
def volume (P : Fin 4 → Fin 3 → ℝ) : ℝ := Matrix.det (Matrix.of fun i => hom (P i))

/-- The sign of the determinant, with the value `-1` at degenerate tetrahedra. -/
noncomputable def volumeSign (P : Fin 4 → Fin 3 → ℝ) : ℤˣ := if 0 < volume P then 1 else -1

theorem volume_ne_zero {P : Fin 4 → Fin 3 → ℝ} (h : AffineIndependent ℝ P) : volume P ≠ 0 := by
  have hl : LinearIndependent ℝ (Matrix.of fun i => hom (P i)).row := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    refine (affineIndependent_iff.1 h) Finset.univ w ?_ ?_ i (Finset.mem_univ i)
    · have := congrFun hw 0
      simpa [hom, Matrix.row, Finset.sum_apply] using this
    · ext k
      have := congrFun hw k.succ
      simpa [hom, Matrix.row, Finset.sum_apply] using this
  have := Matrix.linearIndependent_rows_iff_isUnit.1 hl
  exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero

/-- The determinant as a linear function of the row `a`. -/
noncomputable def rowForm (P : Fin 4 → Fin 3 → ℝ) (a : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ((Matrix.of fun i => hom (P i)).updateRow a v).det
  map_add' := (Matrix.of fun i => hom (P i)).det_updateRow_add a
  map_smul' := (Matrix.of fun i => hom (P i)).det_updateRow_smul a

theorem rowForm_hom (P : Fin 4 → Fin 3 → ℝ) (a : Fin 4) (x : Fin 3 → ℝ) :
    rowForm P a (hom x) = volume (Function.update P a x) := by
  refine congrArg (Matrix.det (n := Fin 4) (R := ℝ)) (Matrix.ext fun i j => ?_)
  rcases eq_or_ne i a with rfl | h
  · simp
  · simp [Matrix.updateRow_ne h, Function.update_of_ne h]

/-- The direction part of the homogeneous coordinates. -/
def homLinear : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := Fin.cons 0 x
  map_add' x y := by ext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp
  map_smul' c x := by ext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp

theorem hom_eq (x p : Fin 3 → ℝ) : hom x = hom p + homLinear (x - p) := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [hom, homLinear]

/-- The determinant vanishes when one corner lies in the plane of the three others. -/
theorem rowForm_eq_zero {P : Fin 4 → Fin 3 → ℝ} {a : Fin 4} {x : Fin 3 → ℝ}
    (h : x ∈ affineSpan ℝ (P '' {a}ᶜ)) : rowForm P a (hom x) = 0 := by
  refine affineSpan_induction (p := fun x => rowForm P a (hom x) = 0) h ?_ ?_
  · rintro x ⟨c, hc, rfl⟩
    refine Matrix.det_zero_of_row_eq (i := a) (j := c) (fun e => hc e.symm) ?_
    ext j
    simp [Matrix.updateRow_ne (show c ≠ a from hc)]
  · intro r u v w hu hv hw
    have : hom (r • (u -ᵥ v) +ᵥ w) = hom w + r • (hom u - hom v) := by
      ext i
      refine Fin.cases ?_ (fun k => ?_) i <;> simp [hom, add_comm]
    rw [this, map_add, map_smul, map_sub, hu, hv, hw]
    simp

/-- Moving a corner to the other side of the plane of the three others changes the sign of the
determinant. -/
theorem volume_mul_neg {P : Fin 4 → Fin 3 → ℝ} {a : Fin 4} {y : Fin 3 → ℝ}
    (hP : volume P ≠ 0) (hy : volume (Function.update P a y) ≠ 0)
    (h : (affineSpan ℝ (P '' {a}ᶜ)).SOppSide (P a) y) :
    volume P * volume (Function.update P a y) < 0 := by
  obtain ⟨⟨p, hp, q, hq, hr⟩, -, -⟩ := h
  have h₁ : rowForm P a (homLinear (P a - p)) = volume P := by
    have := congrArg (rowForm P a) (hom_eq (P a) p)
    rw [map_add, rowForm_eq_zero hp, zero_add, rowForm_hom, Function.update_eq_self] at this
    exact this.symm
  have h₂ : rowForm P a (homLinear (q - y)) = -volume (Function.update P a y) := by
    have := congrArg (rowForm P a) (hom_eq y q)
    rw [map_add, rowForm_eq_zero hq, zero_add, rowForm_hom] at this
    rw [this, ← map_neg, ← map_neg, neg_sub]
  have h₃ := (hr.map homLinear).map (rowForm P a)
  rw [vsub_eq_sub, vsub_eq_sub, h₁, h₂] at h₃
  rcases h₃ with h₃ | h₃ | ⟨r, s, hr, hs, h₃⟩
  · exact absurd h₃ hP
  · exact absurd (neg_eq_zero.1 h₃) hy
  · have h₄ : 0 < volume (Function.update P a y) ^ 2 := by positivity
    have h₅ : r * (volume P * volume (Function.update P a y)) =
        -(s * volume (Function.update P a y) ^ 2) := by
      simp only [smul_eq_mul] at h₃
      linear_combination volume (Function.update P a y) * h₃
    have h₆ : 0 < s * volume (Function.update P a y) ^ 2 := mul_pos hs h₄
    by_contra h₇
    have := mul_nonneg hr.le (not_lt.1 h₇)
    linarith

theorem sign_eq_of_mul_neg {x y : ℝ} {s : ℤˣ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x * (((s : ℤ) : ℝ) * y) < 0) :
    (if 0 < y then 1 else -1 : ℤˣ) = -s * (if 0 < x then 1 else -1) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases lt_or_gt_of_ne hx with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne hy with h₂ | h₂ <;>
    simp only [h₁, h₂, if_true, not_lt.2 h₁.le, not_lt.2 h₂.le, if_false] <;>
    simp at h ⊢ <;> nlinarith

/-- Tetrahedra placed in `ℝ³`, so that matched faces coincide and the two tetrahedra at such a
face lie on opposite sides of it, are oriented by the signs of their determinants. -/
theorem isGluingOrientation_volumeSign (G : PartialGluing n) (P : Fin n → Fin 4 → Fin 3 → ℝ)
    (hP : ∀ t, AffineIndependent ℝ (P t))
    (hface : ∀ f g σ, G.pairing f = some (g, σ) → ∀ c, c ≠ f.2 → P g.1 (σ c) = P f.1 c)
    (hside : ∀ f g σ, G.pairing f = some (g, σ) →
      (affineSpan ℝ (P f.1 '' {f.2}ᶜ)).SOppSide (P f.1 f.2) (P g.1 g.2)) :
    IsGluingOrientation G fun t => volumeSign (P t) := by
  intro f g σ h
  have hσ : (fun c => P g.1 (σ c)) = Function.update (P f.1) f.2 (P g.1 g.2) := by
    funext c
    rcases eq_or_ne c f.2 with rfl | hc
    · rw [Function.update_self, G.pairing_opposite f g σ h]
    · rw [Function.update_of_ne hc, hface f g σ h c hc]
  have hv : volume (Function.update (P f.1) f.2 (P g.1 g.2)) =
      Equiv.Perm.sign σ * volume (P g.1) := by
    rw [← hσ]
    exact Matrix.det_permute σ (Matrix.of fun i => hom (P g.1 i))
  have hf := volume_ne_zero (hP f.1)
  have hg := volume_ne_zero (hP g.1)
  have key := volume_mul_neg hf (y := P g.1 g.2) (by rw [hv]; simp [hg]) (hside f g σ h)
  rw [hv] at key
  exact sign_eq_of_mul_neg hf hg key

/-- For an ordered gluing the signs of an orientation are those of
`OrderedGluing.IsOrientation`. -/
theorem iff_isOrientation (K : OrderedGluing) (ε : Fin K.numTet → ℤˣ) :
    IsGluingOrientation (OrderedGluingSanity.toTetrahedralGluing K).toPartialGluing ε ↔
      K.IsOrientation fun t => ε t := by
  have hs : ∀ i j : Fin 4, Equiv.Perm.sign ((finSuccEquiv' i).trans (finSuccEquiv' j).symm) =
      (-1) ^ (i : ℕ) * (-1) ^ (j : ℕ) := by decide
  have key : ∀ (u v : ℤˣ) (i j : Fin 4), v = -((-1) ^ (i : ℕ) * (-1) ^ (j : ℕ)) * u ↔
      (v : ℤ) * (-1) ^ (j : ℕ) = -(u * (-1) ^ (i : ℕ)) := by decide
  refine ⟨fun h => ⟨fun t => ?_, fun f => ?_⟩, fun h f g σ hf => ?_⟩
  · rcases Int.units_eq_one_or (ε t) with h | h <;> simp [h]
  · exact (key _ _ _ _).1 ((h f _ _ rfl).trans (by rw [← hs]; rfl))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf)
    exact ((key _ _ _ _).2 (h.2 f)).trans (by rw [← hs]; rfl)

/-- The opposite signs of an orientation orient the gluing as well. -/
theorem neg {G : PartialGluing n} {ε : Fin n → ℤˣ} (h : IsGluingOrientation G ε) :
    IsGluingOrientation G (-ε) := fun f g σ hf => by
  rw [Pi.neg_apply, Pi.neg_apply, h f g σ hf, mul_neg]

/-- Two orientations agree on both or on none of two tetrahedra with a common face. -/
theorem mul_eq {G : PartialGluing n} {ε ε' : Fin n → ℤˣ} (h : IsGluingOrientation G ε)
    (h' : IsGluingOrientation G ε') {f g : Fin n × Fin 4} {σ : Equiv.Perm (Fin 4)}
    (hf : G.pairing f = some (g, σ)) : ε g.1 * ε' g.1 = ε f.1 * ε' f.1 := by
  rw [h f g σ hf, h' f g σ hf, mul_mul_mul_comm, Int.units_mul_self, one_mul]

/-- Renumbering the tetrahedra and relabelling their corners keeps a gluing orientable. -/
theorem of_isIso {m : ℕ} {K : TetrahedralGluing (Fin n)} {L : TetrahedralGluing (Fin m)}
    (h : K.IsIso L) (hK : IsOrientableGluing K.toPartialGluing) :
    IsOrientableGluing L.toPartialGluing := by
  obtain ⟨e, π, h⟩ := h
  obtain ⟨ε, hε⟩ := hK
  refine ⟨fun t => Equiv.Perm.sign (π (e.symm t)) * ε (e.symm t), fun f g σ hf => ?_⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf)
  obtain ⟨t, a⟩ := f
  obtain ⟨t, rfl⟩ := e.surjective t
  obtain ⟨a, rfl⟩ := (π t).surjective a
  have h₁ := h (t, a)
  have h₂ := hε (t, a) _ _ rfl
  dsimp only at h₁ h₂
  rw [h₁.1, h₁.2]
  simp only [Equiv.symm_apply_apply, h₂, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
  have := Int.units_mul_self (Equiv.Perm.sign (π t))
  rw [show ∀ p q r s : ℤˣ, -(p * q * r) * (r * s) = -(p * q * (r * r) * s) by
    intro p q r s; rw [neg_mul]; congr 1; ac_rfl, this]
  simp [mul_assoc]

/-- Equal signs orient a gluing all of whose faces are matched by odd bijections. -/
theorem of_odd {G : PartialGluing n}
    (h : ∀ f g σ, G.pairing f = some (g, σ) → Equiv.Perm.sign σ = -1) (s : ℤˣ) :
    IsGluingOrientation G fun _ => s := fun f g σ hf => by rw [h f g σ hf, neg_neg, one_mul]

/-- Two faces of one tetrahedron matched by an even bijection: the gluing is not orientable. -/
theorem not_of_even {G : PartialGluing n} {t : Fin n} {a b : Fin 4} {σ : Equiv.Perm (Fin 4)}
    (h : G.pairing (t, a) = some ((t, b), σ)) (hσ : Equiv.Perm.sign σ = 1) :
    ¬ IsOrientableGluing G := fun ⟨ε, hε⟩ => by
  have := hε _ _ _ h
  rw [hσ, neg_one_mul] at this
  exact units_ne_neg_self _ this

/-- Two tetrahedra with all faces matched by the identity of the labels, which form a 3-sphere, are
oriented by opposite signs. -/
theorem of_double {G : PartialGluing 2} (h : ∀ f, G.pairing f = some ((f.1.rev, f.2), 1)) :
    IsOrientableGluing G := by
  refine ⟨![1, -1], fun f g σ hf => ?_⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((h f).symm.trans hf))
  have key : ∀ t : Fin 2, (![1, -1] : Fin 2 → ℤˣ) t.rev =
      -Equiv.Perm.sign (1 : Equiv.Perm (Fin 4)) * ![1, -1] t := by decide
  exact key f.1

/-- The doubled tetrahedron is such a gluing. -/
theorem double :
    IsOrientableGluing Canon.Models.DoubledTetrahedron.doubleGluing.toPartialGluing :=
  of_double fun _ => rfl

/-- Two faces of one tetrahedron glued by the exchange of two labels: orientable. -/
theorem folded : IsOrientableGluing PartialGluing.Sanity.folded :=
  ⟨_, of_odd (by decide) 1⟩

/-- One tetrahedron with its faces `0` and `1` glued by a rotation of three labels. -/
def twisted : PartialGluing 1 where
  pairing f := if f.2 = 0 then some ((0, 1), Equiv.swap 0 2 * Equiv.swap 0 1)
    else if f.2 = 1 then some ((0, 0), Equiv.swap 0 1 * Equiv.swap 0 2) else none
  pairing_symm := by decide
  pairing_ne := by decide
  pairing_opposite := by decide

/-- A face glued by a rotation makes the gluing non-orientable. -/
theorem not_twisted : ¬ IsOrientableGluing twisted :=
  not_of_even (t := 0) (a := 0) rfl (by decide)

end Published3.IsOrientableGluing.Sanity
