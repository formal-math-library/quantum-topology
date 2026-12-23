import Canon.Other.Proofs.Lemmas.StableHomotopy.SpecialRow
import Canon.Other.Proofs.StableHomotopy.SphereFamily
import Canon.Other.Proofs.StableHomotopy.StableSpan

/-!
# The class of the sphere

The boundary sphere of the disc in `ℝⁿ⁺¹` has as symmetries the elements over one more coordinate
that fix its normal at the base point, a copy of `Hₙ`. The group of the first `n + 1` coordinates
moves the normal to every direction, and the reflection in the coordinate `n - 1` is an involution
of the family of these spheres.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Matrix

namespace StableSymmetryType

variable (P : StableSymmetryType) (n : ℕ)

/-- The coordinates of the ambient `ℝⁿ⁺¹` of the sphere: one after the auxiliary coordinates is
added to the first `n`. -/
abbrev sphereCoords : Finset ℕ := stageCoords n 1

theorem last_mem_sphereCoords : n + 3 ∈ sphereCoords n := by
  simp [stageCoords]

/-- The coordinate of the sphere that is normal at the base point. -/
def sphereNormal : sphereCoords n := ⟨n + 3, last_mem_sphereCoords n⟩

/-- The extended group of the sphere's coordinates, with the elements of sign one that fix the
normal coordinate: a copy of `Hₙ`. -/
abbrev sphereDatum : ThomDatum (sphereCoords n) where
  K := P.extended (sphereCoords n) n
  ρ := P.extendedRho (sphereCoords n) n (disjoint_stageCoords n 1)
  continuous_ρ := P.continuous_extendedRho (sphereCoords n) n (disjoint_stageCoords n 1)
  N :=
    { carrier := {g | P.sign _ n g = 1 ∧ ∀ j, (P.extendedRho _ n (disjoint_stageCoords n 1) g).1
        (sphereNormal n) j = if sphereNormal n = j then 1 else 0}
      mul_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], fun j => by
        simp [Matrix.mul_apply, ha.2, hb.2]⟩
      one_mem' := ⟨map_one _, fun j => by simp [Matrix.one_apply]⟩
      inv_mem' := fun {a} ha => ⟨by simp [ha.1], fun j => by
        rw [map_inv]
        exact ThomDatum.SphereFibration.column_of_row ha.2 j⟩ }
  isClosed_N := by
    have h1 : IsClosed {g : P.extended (sphereCoords n) n | P.sign _ n g = 1} :=
      (isClosed_discrete ({1} : Set ℤˣ)).preimage (continuous_fst.comp continuous_subtype_val)
    have h2 : IsClosed (⋂ j, {g : P.extended (sphereCoords n) n |
        (P.extendedRho _ n (disjoint_stageCoords n 1) g).1 (sphereNormal n) j =
          if sphereNormal n = j then 1 else 0}) :=
      isClosed_iInter fun j => isClosed_eq ((continuous_apply_apply _ _).comp
        ((P.continuous_matrix _).comp (continuous_snd.comp continuous_subtype_val)))
          continuous_const
    convert h1.inter h2
    ext g
    simp

variable {n}

/-- Every unit vector of the coordinates in `T` is the row at `a` of a matrix of `H(T)`. -/
theorem exists_pullback_row_of_ne {T : Finset ℕ} {a b : T} (hab : a ≠ b) (u : T → ℝ)
    (hu : ∑ j, u j ^ 2 = 1) :
    ∃ g : P.pullback T, ∀ j, (P.pullbackRho T g).1 a j = u j := by
  let l := bound T
  let w : Fin l → ℝ := fun i => if h : (i : ℕ) ∈ T then u ⟨i, h⟩ else 0
  have hw : ∑ i, w i ^ 2 = 1 := by
    rw [← hu]
    refine (Fintype.sum_of_injective (fun j : T => (⟨j, lt_bound j.2⟩ : Fin l))
      (fun i j h => Subtype.ext (Fin.mk.inj h)) _ _ (fun i hi => ?_) fun j => ?_).symm
    · simp [w, show (i : ℕ) ∉ T from fun h => hi ⟨⟨i, h⟩, rfl⟩]
    · simp [w, j.2]
  obtain ⟨A, hd, hs, hr⟩ := exists_special_row (T := (T : Set ℕ))
    (a := (⟨a, lt_bound a.2⟩ : Fin l)) (b := ⟨b, lt_bound b.2⟩)
    (fun e => hab (Subtype.ext (Fin.mk.inj e))) a.2 b.2 hw fun i hi => dif_neg hi
  obtain ⟨g, hg⟩ := P.specialOrthogonal_le_range l A hd
  refine ⟨⟨g, by
    change SupportedOn _ (P.ρ l g).1
    rw [hg]
    exact hs⟩, fun j => ?_⟩
  change (P.ρ l g).1 _ _ = _
  rw [hg]
  exact (hr _).trans (dif_pos j.2)

variable (n)

theorem exists_pullback_row (hn : 0 < n) (u : sphereCoords n → ℝ) (hu : ∑ j, u j ^ 2 = 1) :
    ∃ g : P.pullback (sphereCoords n),
      ∀ j, (P.pullbackRho (sphereCoords n) g).1 (sphereNormal n) j = u j :=
  P.exists_pullback_row_of_ne (a := sphereNormal n) (b := ⟨n - 1, last_mem_stageCoords hn 1⟩)
    (fun e => absurd (congrArg Subtype.val e) (by simp only [sphereNormal]; omega)) u hu

/-- The family of the spheres in `ℝⁿ⁺¹`: the group of sign one, transitive on unit vectors, and
the stabiliser `Hₙ` of the normal coordinate. -/
def sphereFibration (hn : 0 < n) : (P.sphereDatum n).SphereFibration where
  last := sphereNormal n
  group := (P.sign (sphereCoords n) n).ker
  isClosed_group := by
    change IsClosed ((fun g : P.extended (sphereCoords n) n => g.1.1) ⁻¹' {1})
    exact (isClosed_discrete _).preimage (continuous_fst.comp continuous_subtype_val)
  mem_N _ := Iff.rfl
  exists_row u hu := by
    obtain ⟨g, hg⟩ := P.exists_pullback_row n hn u hu
    refine ⟨P.toExtended _ n (disjoint_stageCoords n 1) g, rfl, fun j => ?_⟩
    change (P.extendedRho _ n (disjoint_stageCoords n 1) (P.toExtended _ n _ g)).1 _ j = u j
    rw [P.coe_extendedRho_toExtended]
    exact hg j

variable {P n}

namespace Splitting

variable (hn : 0 < n) (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

theorem signHom_mem_symmetries (e : ℤˣ) :
    σ.signHom (last_mem_stageCoords hn 1) e ∈ (P.sphereFibration n hn).symmetries := by
  refine ⟨fun h => ?_, fun j => ?_⟩
  · change P.sign _ n (_ * h * _⁻¹) = 1 ↔ P.sign _ n h = 1
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left]
  · change (P.extendedRho _ n (disjoint_stageCoords n 1) _).1 (sphereNormal n) j = _
    rw [σ.coe_extendedRho_signHom]
    have hne : (sphereNormal n : ℕ) ≠ n - 1 := by simp [sphereNormal]; omega
    by_cases hj : sphereNormal n = j
    · subst hj
      simp [hne, sphereFibration]
    · simp [hj, sphereFibration]

/-- The reflection in the coordinate `n - 1`, as a symmetry of the family of spheres. -/
def sphereSymmetry : TwoGroup →* (P.sphereFibration n hn).symmetries :=
  ((σ.signHom (last_mem_stageCoords hn 1)).codRestrict _ (σ.signHom_mem_symmetries hn)).comp
    (MulEquiv.ofBijective signToTwo ⟨signToTwo_injective, signToTwo_surjective⟩).symm.toMonoidHom

/-- The universal family of `n`-spheres as an equivariant map into `Σⁿ MTHₙ^β`: the
Pontryagin–Thom collapse of the spheres `Hₙ₊₁ / Hₙ` over the classifying space of `Hₙ₊₁`. Its
source is the model `sphereSource` of `Σⁿ (BHₙ₊₁)₊` and its target the model of `Σⁿ MTHₙ^β` in
which the spheres live. The map depends on `P` and `n` alone, as there is exactly one splitting
`σ`.


-/
def sphereClass : (P.sphereFibration n hn).borelSource (σ.sphereSymmetry hn) ⟶
    (P.sphereFibration n hn).borelTarget (σ.sphereSymmetry hn) :=
  (P.sphereFibration n hn).borelSphereMap _

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
