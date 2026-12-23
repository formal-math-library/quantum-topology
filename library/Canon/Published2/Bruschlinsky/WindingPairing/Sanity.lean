/-
Tests for `Canon.Published2.Bruschlinsky.WindingPairing`.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Published2.Bruschlinsky.WindingPairing

/-!
# Tests for the pairing of maps to the circle with loops

The pairing is computed from a continuous angle along the loop.  The circle and the torus have the
expected values; loops of finite order pair to zero.  The pairing is natural, does not depend on the
base point, and on a path-connected, locally path-connected space the class of a map is zero when
all its winding numbers are.
-/

namespace Published2.Bruschlinsky.WindingPairingSanity

open unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X}

/-- The homology class of a loop. -/
noncomputable def loopClass (γ : Path x x) : Additive (Abelianization (FundamentalGroup X x)) :=
  Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))

/-- Every homology class is the class of a loop. -/
theorem loopClass_surjective :
    Function.Surjective
      (loopClass : Path x x → Additive (Abelianization (FundamentalGroup X x))) := by
  intro a
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective a.toMul
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  exact ⟨p, congrArg Additive.ofMul hγ⟩

/-- **The value by a continuous angle.**  If `θ` is an angle of the map `u` along the loop `γ`, it
grows by `2π` times the pairing. -/
theorem windingPairing_eq_iff (u : C(X, Circle)) (γ : Path x x) (θ : C(I, ℝ))
    (hθ : ∀ t, Circle.exp (θ t) = u (γ t)) (k : ℤ) :
    windingPairing x (homotopyClass u) (loopClass γ) = k ↔ θ 1 - θ 0 = k * (2 * Real.pi) := by
  have h := Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map u.continuous) θ hθ k
  rw [sub_eq_iff_eq_add', ← h, ← Multiplicative.toAdd.apply_eq_iff_eq]
  exact (congrArg (· = k) (congrArg Multiplicative.toAdd
    (Circle.ofAdd_round_monodromy_exp _ _))).to_iff

/-- The identity of the circle and the loop that runs `k` times around it are paired to `k`. -/
theorem windingPairing_circle (a : ℝ) (k : ℤ) :
    windingPairing _ (homotopyClass (.id Circle)) (loopClass (Circle.loop a k)) = k :=
  (windingPairing_eq_iff _ _ ⟨fun t => a + k * t * (2 * Real.pi), by fun_prop⟩ (fun _ => rfl) k).2
    (by simp)

/-- Naturality: the pairing with the image of a loop under `f` is the pairing of the pulled back
class with the loop. -/
theorem windingPairing_map (f : C(X, Y)) (a : BruschlinskyGroup Y) (γ : Path x x) :
    windingPairing (f x) a (loopClass (γ.map f.continuous)) =
      windingPairing x (pullback f a) (loopClass γ) := by
  obtain ⟨u, rfl⟩ := (homotopyCon Y).mk'_surjective a
  rfl

/-- The torus: the two projections and the loop that runs `m` times around the first circle and `n`
times around the second. -/
theorem windingPairing_torus (a b : ℝ) (m n : ℤ) :
    windingPairing _ (homotopyClass .fst)
        (loopClass ((Circle.loop a m).prod (Circle.loop b n))) = m ∧
      windingPairing _ (homotopyClass .snd)
        (loopClass ((Circle.loop a m).prod (Circle.loop b n))) = n :=
  ⟨(windingPairing_map .fst (homotopyClass (.id Circle)) _).symm.trans (windingPairing_circle a m),
    (windingPairing_map .snd (homotopyClass (.id Circle)) _).symm.trans (windingPairing_circle b n)⟩

/-- A homology class of finite order is paired to zero with every map. -/
theorem windingPairing_eq_zero_of_nsmul (a : BruschlinskyGroup X)
    {c : Additive (Abelianization (FundamentalGroup X x))} {n : ℕ} (hn : n ≠ 0) (hc : n • c = 0) :
    windingPairing x a c = 0 := by
  have h := map_nsmul (windingPairing x a) n c
  rw [hc, map_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_left hn

/-- On a path-connected, locally path-connected space a map whose winding numbers all vanish is
homotopic to a constant: the pairing is injective in the class of the map. -/
theorem windingPairing_injective [PathConnectedSpace X] [LocallyPathConnectedSpace X] :
    Function.Injective (windingPairing x) := by
  intro a b hab
  obtain ⟨u, rfl⟩ := (homotopyCon X).mk'_surjective a
  obtain ⟨v, rfl⟩ := (homotopyCon X).mk'_surjective b
  refine (homotopyCon X).eq.2 (Circle.homotopic_of_fundamentalGroupEquiv_map_eq u v x fun γ => ?_)
  rw [← Circle.ofAdd_round_monodromy_exp, ← Circle.ofAdd_round_monodromy_exp]
  exact congrArg Multiplicative.ofAdd
    (DFunLike.congr_fun hab (Additive.ofMul (Abelianization.of γ)))

/-- The pairing does not depend on the base point: it has the same value on a loop and on the loop
carried along a path. -/
theorem windingPairing_conj {y : X} (a : BruschlinskyGroup X) (p : Path x y) (γ : Path x x) :
    windingPairing y a (loopClass (p.symm.trans (γ.trans p))) =
      windingPairing x a (loopClass γ) := by
  obtain ⟨u, rfl⟩ := (homotopyCon X).mk'_surjective a
  have h := Circle.fundamentalGroupEquiv_mulEquivOfPath (p.map u.continuous)
    (FundamentalGroup.map u x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
  rw [← FundamentalGroup.map_fundamentalGroupMulEquivOfPath, ← Circle.ofAdd_round_monodromy_exp,
    ← Circle.ofAdd_round_monodromy_exp] at h
  exact congrArg Multiplicative.toAdd h

end Published2.Bruschlinsky.WindingPairingSanity
