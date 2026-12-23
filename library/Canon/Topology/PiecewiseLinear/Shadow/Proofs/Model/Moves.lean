/-
Elementary PL homeomorphisms of four-space.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CollarStep
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Inverse
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Chart

/-!
# Elementary PL homeomorphisms of `ℝ⁴`

Shears by piecewise affine functions, permutations and scalings of the coordinates and
translations, the moves by which germs are brought to normal form.

## Main definitions and results

* `HandleCalculus.Shadow.shearCoord`, `HandleCalculus.Shadow.permCoord`, `HandleCalculus.Shadow.scaleCoord`,
  `HandleCalculus.Shadow.translateBy`: the moves, each a PL homeomorphism.
-/

noncomputable section

open Set Function Canon Canon.Ends

namespace HandleCalculus.Shadow

variable {s : Set (Fin 4 → ℝ)}

/-- A coordinate is piecewise affine. -/
theorem isPiecewiseAffineOn_coord (i : Fin 4) :
    IsPiecewiseAffineOn (fun y : Fin 4 → ℝ => y i) s :=
  (isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).toContinuousAffineMap s)

/-- The absolute value of a coordinate is piecewise affine. -/
theorem isPiecewiseAffineOn_absCoord (i : Fin 4) :
    IsPiecewiseAffineOn (fun y : Fin 4 → ℝ => |y i|) s :=
  (isPiecewiseAffineOn_abs univ).comp (isPiecewiseAffineOn_coord i) (mapsTo_univ _ _)

/-- A function of the other coordinates is added to the coordinate `i`. -/
def shearCoord (i : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (hf : ∀ y a, f (update y i a) = f y) :
    (Fin 4 → ℝ) ≃ (Fin 4 → ℝ) where
  toFun y := update y i (y i + f y)
  invFun y := update y i (y i - f y)
  left_inv y := by simp [hf]
  right_inv y := by simp [hf]

@[simp] theorem shearCoord_apply (i : Fin 4) (f : (Fin 4 → ℝ) → ℝ)
    (hf : ∀ y a, f (update y i a) = f y) (y : Fin 4 → ℝ) :
    shearCoord i f hf y = update y i (y i + f y) := rfl

/-- Shears by piecewise affine functions are PL homeomorphisms. -/
theorem isPLAut_shearCoord (i : Fin 4) {f : (Fin 4 → ℝ) → ℝ}
    (hf : ∀ y a, f (update y i a) = f y) (hfa : IsPiecewiseAffineOn f univ) :
    IsPLAut (shearCoord i f hf) :=
  ⟨isPiecewiseAffineOn_update i (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.id ℝ (Fin 4 → ℝ)) univ)
    (isPiecewiseAffineOn_add (isPiecewiseAffineOn_coord i) hfa),
   isPiecewiseAffineOn_update i (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.id ℝ (Fin 4 → ℝ)) univ)
    (isPiecewiseAffineOn_sub (isPiecewiseAffineOn_coord i) hfa)⟩

/-- The coordinates are permuted: the new coordinate `k` is the old one `σ k`. -/
def permCoord (σ : Equiv.Perm (Fin 4)) : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ) where
  toFun y k := y (σ k)
  invFun y k := y (σ.symm k)
  left_inv y := by simp
  right_inv y := by simp

@[simp] theorem permCoord_apply (σ : Equiv.Perm (Fin 4)) (y : Fin 4 → ℝ) (k : Fin 4) :
    permCoord σ y k = y (σ k) := rfl

/-- Permutations of the coordinates are PL homeomorphisms. -/
theorem isPLAut_permCoord (σ : Equiv.Perm (Fin 4)) : IsPLAut (permCoord σ) :=
  ⟨isPiecewiseAffineOn_pi fun k => isPiecewiseAffineOn_coord (σ k),
    isPiecewiseAffineOn_pi fun k => isPiecewiseAffineOn_coord (σ.symm k)⟩

/-- The coordinate `i` is multiplied by a number that is not zero. -/
def scaleCoord (i : Fin 4) (c : ℝ) (hc : c ≠ 0) : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ) where
  toFun y := update y i (c * y i)
  invFun y := update y i (c⁻¹ * y i)
  left_inv y := by simp [hc]
  right_inv y := by simp [hc]

@[simp] theorem scaleCoord_apply (i : Fin 4) (c : ℝ) (hc : c ≠ 0) (y : Fin 4 → ℝ) :
    scaleCoord i c hc y = update y i (c * y i) := rfl

/-- Scalings of a coordinate are PL homeomorphisms. -/
theorem isPLAut_scaleCoord (i : Fin 4) (c : ℝ) (hc : c ≠ 0) : IsPLAut (scaleCoord i c hc) :=
  ⟨isPiecewiseAffineOn_update i (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.id ℝ (Fin 4 → ℝ)) univ)
    (isPiecewiseAffineOn_const_mul c (isPiecewiseAffineOn_coord i)),
   isPiecewiseAffineOn_update i (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.id ℝ (Fin 4 → ℝ)) univ)
    (isPiecewiseAffineOn_const_mul c⁻¹ (isPiecewiseAffineOn_coord i))⟩

/-- The translation that takes `x` to `0`. -/
def translateBy (x : Fin 4 → ℝ) : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ) where
  toFun y := y - x
  invFun y := y + x
  left_inv y := by simp
  right_inv y := by simp

@[simp] theorem translateBy_apply (x y : Fin 4 → ℝ) : translateBy x y = y - x := rfl

/-- Translations are PL homeomorphisms. -/
theorem isPLAut_translateBy (x : Fin 4 → ℝ) : IsPLAut (translateBy x) :=
  ⟨(isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ (Fin 4 → ℝ) -
      ContinuousAffineMap.const ℝ (Fin 4 → ℝ) x) univ).congr fun _ _ => by simp [translateBy],
    (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ (Fin 4 → ℝ) +
      ContinuousAffineMap.const ℝ (Fin 4 → ℝ) x) univ).congr fun _ _ => by simp [translateBy]⟩

/-- A germ equal to a translated one at the origin. -/
theorem HasGerm.of_translate {X Y : Set (Fin 4 → ℝ)} {x : Fin 4 → ℝ} {C : Set (Fin 3 → ℝ)}
    (h : HasGerm Y 0 C) (hX : ∀ᶠ y in nhds x, y ∈ X ↔ y - x ∈ Y) : HasGerm X x C :=
  HasGerm.comap (isPLAut_translateBy x) (by simpa using h) hX

/-- The identity is a PL homeomorphism. -/
theorem IsPLAut.refl : IsPLAut (Equiv.refl (Fin 4 → ℝ)) :=
  ⟨isPiecewiseAffineOn_pi fun i => isPiecewiseAffineOn_coord i,
    isPiecewiseAffineOn_pi fun i => isPiecewiseAffineOn_coord i⟩

end HandleCalculus.Shadow
