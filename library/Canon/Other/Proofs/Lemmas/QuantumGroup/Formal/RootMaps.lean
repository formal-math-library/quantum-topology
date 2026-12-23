import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Comultiplication
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootComplete
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.StandardData

/-!
# Maps between the completed tensor powers of `U_√ℏ`

Placing a completed tensor power of `U_√ℏ` in some of the legs of a higher one, and the
comultiplication of `U_√ℏ`, the extension of that of `U_ℏ` to series in `√ℏ`.

## Main definitions

* `Canon.FormalQuantumGroup.rootPlace`: a power placed in legs of another.
* `Canon.FormalQuantumGroup.IsStandardData.rootComul`: the comultiplication.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon

namespace HAdic

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- The substitution `ℏ ↦ (√ℏ) ^ 2` leaves constant series alone. -/
theorem squareParameter_C (x : A) : squareParameter (k := k) (C x) = C x := by
  ext i
  rw [coeff_squareParameter]
  rcases i.even_or_odd' with ⟨j, rfl | rfl⟩ <;> simp [coeff_C]

/-- The substitution `ℏ ↦ (√ℏ) ^ 2` commutes with maps of coefficients. -/
theorem mapAlgHom_squareParameter (g : A →ₐ[k] B) (u : PowerSeries A) :
    mapAlgHom g (squareParameter (k := k) u) = squareParameter (k := k) (mapAlgHom g u) := by
  ext m
  by_cases h : Even m <;> simp [coeff_squareParameter, mapAlgHom_apply, h]

/-- An extension whose values are substituted series takes a substituted series to the
substituted extension. -/
theorem extend_squareParameter (ψ : A →ₐ[k] PowerSeries B) (u : PowerSeries A) :
    extend ((squareParameter (k := k)).comp ψ) (squareParameter (k := k) u) =
      squareParameter (k := k) (extend ψ u) := by
  refine PowerSeries.ext fun m ↦ ?_
  induction m using Nat.strong_induction_on generalizing u with
  | _ m ih =>
    obtain ⟨c, v, rfl⟩ : ∃ c v, u = C c + X * v :=
      ⟨constantCoeff u, mk fun j ↦ coeff (j + 1) u,
        (eq_shift_mul_X_add_const u).trans (by rw [commute_X _, add_comm])⟩
    have hA : squareParameter (k := k) (X : PowerSeries A) = X ^ 2 := by
      simpa using squareParameter_X_pow (k := k) (A := A) 1
    have hB : squareParameter (k := k) (X : PowerSeries B) = X ^ 2 := by
      simpa using squareParameter_X_pow (k := k) (A := B) 1
    simp only [map_add, map_mul, squareParameter_C, hA, hB, map_pow, extend_apply_C, extend_X,
      AlgHom.comp_apply]
    congr 1
    rw [coeff_X_pow_mul', coeff_X_pow_mul']
    split_ifs with h
    · exact ih _ (by omega) v
    · rfl

end HAdic

namespace FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {a : I → I → ℤ} {d : I → kˣ} {m n : ℕ}

variable (a d) in
/-- A completed tensor power of `U_√ℏ` in the legs `σ` of a higher one, with `1` elsewhere. -/
def rootPlace (σ : Fin m ↪ Fin n) : RootPower a d m →ₐ[PowerSeries k] RootPower a d n :=
  let f : RootPower a d m →ₐ[k] RootPower a d n :=
    (rootRelationIdeal a d m).ringCon.liftₐ
      ((rootMk a d n).comp (mapAlgHom (placeLegs σ))) fun x y hxy ↦ by
        refine rootMk_eq_rootMk_iff.2 ?_
        simp only [RingHom.coe_coe]
        rw [← map_sub]
        refine HAdic.map_mem_closedSpan (mapAlgHom (placeLegs σ)).toRingHom
          (by simp [mapAlgHom_apply, PowerSeries.map_X]) ?_ ((TwoSidedIdeal.rel_iff _ _ _).1 hxy)
        rintro _ ⟨_, ⟨i, r, hr, rfl⟩, rfl⟩
        exact HAdic.subset_closedSpan _ ⟨_, ⟨σ i, r, hr, rfl⟩,
          ((HAdic.mapAlgHom_squareParameter _ _).trans (congrArg _
            (HAdic.mapAlgHom_placeLegs_legSeries σ i r))).symm⟩
  { f.toRingHom with
    commutes' := fun r ↦ by
      change rootMk a d n (mapAlgHom (placeLegs σ) (scalarSeries r)) = rootMk a d n (scalarSeries r)
      congr 1
      ext j
      simp [scalarSeries, mapAlgHom_apply] }

theorem rootPlace_rootMk (σ : Fin m ↪ Fin n) (u : PowerSeries (⨂[k] _ : Fin m, Free I k)) :
    rootPlace a d σ (rootMk a d m u) = rootMk a d n (mapAlgHom (placeLegs σ) u) :=
  rfl

/-- Placing a leg places it. -/
theorem rootPlace_rootLeg (σ : Fin m ↪ Fin n) (i : Fin m) (x : FormalQuantumGroup a d) :
    rootPlace a d σ (rootLeg a d i x) = rootLeg a d (σ i) x := by
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) x
  change rootPlace a d σ (rootLeg a d i (mk a d u)) = rootLeg a d (σ i) (mk a d u)
  rw [rootLeg_mk, rootPlace_rootMk, HAdic.mapAlgHom_squareParameter,
    HAdic.mapAlgHom_placeLegs_legSeries, rootLeg_mk]

/-- Different legs commute. -/
theorem commute_rootPlace {σ : Fin 1 ↪ Fin n} {τ : Fin 1 ↪ Fin n} (h : σ 0 ≠ τ 0)
    (x y : RootPower a d 1) : Commute (rootPlace a d σ x) (rootPlace a d τ y) := by
  obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) x
  obtain ⟨v, rfl⟩ := rootMk_surjective (a := a) (d := d) y
  rw [rootPlace_rootMk, rootPlace_rootMk]
  refine Commute.map (HAdic.commute_of_coeff fun p q ↦ ?_) _
  simp only [mapAlgHom_apply, coeff_map]
  rw [RingHom.coe_coe, RingHom.coe_coe, placeLegs]
  exact commute_tensorPowerLift _ (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun i x ↦ (commute_placeLegs_single (σ := τ)
      (fun j ↦ by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact h.symm) _ x).symm) _

/-- Legs in different places commute. -/
theorem commute_rootLeg {i j : Fin n} (hij : i ≠ j) (x y : FormalQuantumGroup a d) :
    Commute (rootLeg a d i x) (rootLeg a d j y) := by
  have := commute_rootPlace (a := a) (d := d)
    (σ := ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩)
    (τ := ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim _ _⟩) hij
    (rootLeg a d 0 x) (rootLeg a d 0 y)
  rwa [rootPlace_rootLeg, rootPlace_rootLeg] at this

variable {D : CartanDatum I} {w : List I}

omit [Algebra ℚ k] in
/-- The scalings of standard data symmetrise the Cartan matrix. -/
theorem IsStandardData.symmetric (h : IsStandardData D d w) (i j : I) :
    (d i : k) * (D.a i j : k) = (d j : k) * (D.a j i : k) := by
  rw [h.coe_scaling, h.coe_scaling]
  exact_mod_cast congrArg (Int.cast : ℤ → k) (D.symmetrizable i j)

/-- The comultiplication of `U_√ℏ` of standard data. -/
def IsStandardData.rootComul (h : IsStandardData D d w) :
    RootPower D.a d 1 →ₐ[PowerSeries k] RootPower D.a d 2 :=
  let leg : (⨂[k] _ : Fin 1, Free I k) →ₐ[k] Free I k :=
    tensorPowerLift (fun _ ↦ AlgHom.id k (Free I k))
      fun i j hij _ _ ↦ absurd (Subsingleton.elim i j) hij
  let φ : (⨂[k] _ : Fin 1, Free I k) →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, Free I k) :=
    (HAdic.squareParameter (k := k)).comp ((comul d).comp leg)
  let f : RootPower D.a d 1 →ₐ[k] RootPower D.a d 2 :=
    (rootRelationIdeal D.a d 1).ringCon.liftₐ ((rootMk D.a d 2).comp (HAdic.extend φ))
      fun x y hxy ↦ by
        refine rootMk_eq_rootMk_iff.2 ?_
        simp only [RingHom.coe_coe]
        rw [← map_sub]
        refine HAdic.map_mem_closedSpan (HAdic.extend φ).toRingHom (HAdic.extend_X _) ?_
          ((TwoSidedIdeal.rel_iff _ _ _).1 hxy)
        rintro _ ⟨_, ⟨i, r, hr, rfl⟩, rfl⟩
        have e : HAdic.extend ((comul d).comp leg) (legSeries (k := k) i r) =
            HAdic.extend (comul d) r := by
          rw [← HAdic.extend_map_right, Subsingleton.elim i 0]
          exact congrArg _ (oneLeg_legSeries r)
        change HAdic.extend φ (HAdic.squareParameter (k := k) (legSeries (k := k) i r)) ∈ _
        rw [HAdic.extend_squareParameter, e]
        change _ ∈ rootRelationIdeal D.a d 2
        rw [mem_rootRelationIdeal_iff,
          HAdic.evenPart_squareParameter, HAdic.oddPart_squareParameter]
        exact ⟨extend_comul_mem h.symmetric D.a_self (fun i j hij ↦ D.a_nonpos hij)
          (HAdic.subset_closedSpan _ hr), TwoSidedIdeal.zero_mem _⟩
  { f.toRingHom with
    commutes' := fun r ↦ by
      change rootMk D.a d 2 (HAdic.extend φ (scalarSeries r)) = rootMk D.a d 2 (scalarSeries r)
      rw [HAdic.extend_scalarSeries] }

/-- The comultiplication of `U_√ℏ` extends that of `U_ℏ`. -/
theorem IsStandardData.rootComul_rootLeg (h : IsStandardData D d w)
    (u : PowerSeries (Free I k)) :
    h.rootComul (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d u)) =
      rootMk D.a d 2 (HAdic.squareParameter (k := k) (HAdic.extend (comul d) u)) := by
  change rootMk D.a d 2 (HAdic.extend _ (HAdic.squareParameter (k := k) (legSeries (k := k) 0 u))) =
    _
  rw [HAdic.extend_squareParameter, ← HAdic.extend_map_right]
  exact congrArg _ (congrArg _ (congrArg _ (oneLeg_legSeries u)))

end FormalQuantumGroup

end Canon

end
