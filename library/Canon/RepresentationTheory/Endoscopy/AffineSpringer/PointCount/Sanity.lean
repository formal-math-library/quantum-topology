import Canon.RepresentationTheory.Endoscopy.AffineSpringer.PointCount

noncomputable section

universe u

open AlgebraicGeometry nonZeroDivisors

namespace AlgebraicGeometry

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  (R : Type*) [CommRing R] [Algebra k R] (γ : HopfAlgebra.lieAlgebra k H (LaurentSeries R))

/-- With `Λ` trivial the quotient `Z_γ = X_γ/Λ` is `X_γ`: the class map is injective.
See more: clay-harmonic-analysis-trace-formula, §9.3, unnumbered.
Catalogue: nt-con-the-quotient-scheme-z-x-z. -/
theorem affineSpringerQuotient_bot_mk_injective :
    Function.Injective (Quotient.mk'' : affineSpringerFiber k H R γ →
      affineSpringerQuotient k H R γ ⊥) := by
  intro x y h
  obtain ⟨g, hg⟩ := Quotient.exact' h
  replace hg : g • y = x := hg
  rw [Subgroup.smul_def, Subgroup.mem_bot.mp g.2, one_smul] at hg
  exact hg.symm

/-- At `γ = 0` the centraliser is the whole loop group and `M_v(0) = Gr`, so the quotient
`Z_0 = Gr/G(F̄_v)` by the whole centraliser (`Λ = ⊤`) is a single point.
See more: clay-harmonic-analysis-trace-formula, §9.3, unnumbered.
Catalogue: nt-con-the-quotient-scheme-z-x-z. -/
theorem affineSpringerQuotient_zero_top_unique :
    Nonempty (Unique (affineSpringerQuotient k H R 0 ⊤)) := by
  have hfix : ∀ g : LoopGroup k H R, g • WithConv.toConv
      ((0 : HopfAlgebra.lieAlgebra k H (LaurentSeries R)) :
        HopfAlgebra.LinearForms k H (LaurentSeries R)) = WithConv.toConv 0 := fun g => by
    change _ * _ * _ = _
    simp
  have hfib : ∀ g : LoopGroup k H R,
      (QuotientGroup.mk g : AffineGrassmannian k H R) ∈ affineSpringerFiber k H R 0 := by
    intro g
    refine ⟨g, rfl, ⟨0, ?_⟩⟩
    rw [hfix]
    refine DFunLike.ext _ _ fun a => ?_
    simp [lieArcToLoop]
  have hcen : ∀ g : LoopGroup k H R, g ∈ loopCentralizer k H R 0 := hfix
  refine ⟨{ default := Quotient.mk'' ⟨_, hfib 1⟩, uniq := fun z => ?_ }⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := Quotient.mk''_surjective z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  refine Quotient.sound' ⟨⟨⟨g, hcen g⟩, Subgroup.mem_top _⟩, ?_⟩
  apply Subtype.ext
  change g • (QuotientGroup.mk 1 : AffineGrassmannian k H R) = QuotientGroup.mk g
  exact congrArg QuotientGroup.mk (mul_one g)

end AlgebraicGeometry

namespace MulAction

/-- The quotient of `ℤˣ` by its regular action is a single point.
See more: clay-harmonic-analysis-trace-formula, §9.3, unnumbered.
Catalogue: nt-con-the-partition-z-by-the-sign-of. -/
instance unitsIntQuotientUnique : Unique (orbitRel.Quotient ℤˣ ℤˣ) where
  default := Quotient.mk'' 1
  uniq z := by
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective z
    exact Quotient.sound' ⟨x, by simp⟩

/-- Toy model: for `Λ = X = ℤˣ`, `σ x = -x`, `κ = id`, the unique point is in `Z⁻` (`λ = -1`).
See more: clay-harmonic-analysis-trace-formula, §9.3, unnumbered.
Catalogue: nt-con-the-partition-z-by-the-sign-of. -/
theorem kappaSignPart_units_neg :
    kappaSignPart (Λ := ℤˣ) (X := ℤˣ) (fun x => -x) (MonoidHom.id ℤˣ) (-1) = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective z
  exact ⟨x, -1, rfl, by simp, rfl⟩

/-- Toy model: for `Λ = X = ℤˣ`, `σ x = -x`, `κ = id`, the part `Z⁺` is empty.
See more: clay-harmonic-analysis-trace-formula, §9.3, unnumbered.
Catalogue: nt-con-the-partition-z-by-the-sign-of. -/
theorem kappaSignPart_units_pos :
    kappaSignPart (Λ := ℤˣ) (X := ℤˣ) (fun x => -x) (MonoidHom.id ℤˣ) 1 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z => ?_
  rintro ⟨x, l, -, h, hl⟩
  rw [MonoidHom.id_apply] at hl
  rw [hl, one_smul] at h
  exact units_ne_neg_self x h.symm

/-- For trivial `κ` the part `Z⁻` is empty, whatever the action and the twist.
See more: clay-harmonic-analysis-trace-formula, §9.3, unnumbered.
Catalogue: nt-con-the-partition-z-by-the-sign-of. -/
theorem kappaSignPart_one_neg {Λ X : Type*} [Group Λ] [MulAction Λ X] (σ : X → X) :
    kappaSignPart σ (1 : Λ →* ℤˣ) (-1) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z => ?_
  rintro ⟨x, l, -, -, hl⟩
  rw [MonoidHom.one_apply] at hl
  exact units_ne_neg_self 1 hl

/-- For trivial `κ` the `κ`-count `#Z⁺ − #Z⁻` equals the stable count `#Z^{st}` (`H = G`).
See more: clay-harmonic-analysis-trace-formula, §9.3, unnumbered.
Catalogue: nt-con-geometric-point-counting-counterparts-of-g-h-and-st-h. -/
theorem kappaPointCount_one {Λ X : Type*} [Group Λ] [MulAction Λ X] (σ : X → X) :
    kappaPointCount σ (1 : Λ →* ℤˣ) = stablePointCount (Λ := Λ) σ := by
  have h : kappaSignPart σ (1 : Λ →* ℤˣ) 1 = twistedRationalPoints σ := by
    ext z
    simp only [kappaSignPart, twistedRationalPoints, MonoidHom.one_apply, and_true,
      Set.mem_ofPred_eq]
  rw [kappaPointCount, stablePointCount, h, kappaSignPart_one_neg, Set.ncard_empty,
    Nat.cast_zero, sub_zero]

/-- Toy model: `#Z⁺ − #Z⁻ = 0 − 1 = -1` for `Λ = X = ℤˣ`, `σ x = -x`, `κ = id`.
See more: clay-harmonic-analysis-trace-formula, §9.3, unnumbered.
Catalogue: nt-con-geometric-point-counting-counterparts-of-g-h-and-st-h. -/
theorem kappaPointCount_units_neg :
    kappaPointCount (Λ := ℤˣ) (X := ℤˣ) (fun x => -x) (MonoidHom.id ℤˣ) = -1 := by
  rw [kappaPointCount, kappaSignPart_units_pos, kappaSignPart_units_neg, Set.ncard_empty,
    Set.ncard_univ, Nat.card_unique]
  norm_num

/-- Toy model: `#Z^{st} = 1` for `Λ = X = ℤˣ`, `σ x = -x` (a point rational only up to `λ = -1`).
See more: clay-harmonic-analysis-trace-formula, §9.3, unnumbered.
Catalogue: nt-con-geometric-point-counting-counterparts-of-g-h-and-st-h. -/
theorem stablePointCount_units_neg :
    stablePointCount (Λ := ℤˣ) (X := ℤˣ) (fun x => -x) = 1 := by
  have h : twistedRationalPoints (Λ := ℤˣ) (X := ℤˣ) (fun x => -x) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective z
    exact ⟨x, -1, rfl, by simp⟩
  rw [stablePointCount, h, Set.ncard_univ, Nat.card_unique]

end MulAction

namespace AlgebraicGeometry.AffineSpace

/-- `#𝔸^n(k) = #k ^ #n`: the affine `n`-space over `F_q` has `q^n` rational points.
See more: clay-harmonic-analysis-trace-formula, §9.3, unnumbered.
Catalogue: nt-con-the-factor-q-d-as-the-point-count-of-an-affine-space. -/
theorem rationalPointCount_eq (n k : Type u) [Finite n] [Field k] :
    rationalPointCount n k = Nat.card k ^ Nat.card n := by
  rw [rationalPointCount, Nat.card_congr (homOverEquiv (n := n) (Spec (CommRingCat.of k))),
    Nat.card_congr (Equiv.arrowCongr (Equiv.refl n)
      (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toEquiv), Nat.card_fun]

/-- `#𝔸³(F₂) = 8`.
See more: clay-harmonic-analysis-trace-formula, §9.3, unnumbered.
Catalogue: nt-con-the-factor-q-d-as-the-point-count-of-an-affine-space. -/
theorem rationalPointCount_fin_three_zmod_two : rationalPointCount (Fin 3) (ZMod 2) = 8 := by
  rw [rationalPointCount_eq, Nat.card_zmod, Nat.card_fin]
  norm_num

/-- `𝔸⁰` is a point: `#𝔸⁰(k) = q⁰ = 1` for every field `k`, finite or not.
See more: clay-harmonic-analysis-trace-formula, §9.3, unnumbered.
Catalogue: nt-con-the-factor-q-d-as-the-point-count-of-an-affine-space. -/
theorem rationalPointCount_empty (k : Type u) [Field k] : rationalPointCount PEmpty k = 1 := by
  rw [rationalPointCount_eq]
  simp

end AlgebraicGeometry.AffineSpace

namespace FractionalIdeal

/-- A spanning fractional ideal of `ℤ` in `ℚ` is principal with a nonzero generator.
See more: clay-harmonic-analysis-trace-formula, §9.4, unnumbered.
Catalogue: nt-con-compactified-jacobian. -/
theorem exists_eq_spanSingleton_int (I : FractionalIdeal ℤ⁰ ℚ) (hI : ∃ u : ℚˣ, (u : ℚ) ∈ I) :
    ∃ a : ℚˣ, I = spanSingleton ℤ⁰ (a : ℚ) := by
  obtain ⟨u, hu⟩ := hI
  refine ⟨Units.mk0 (Submodule.IsPrincipal.generator (I : Submodule ℤ ℚ)) fun h0 => ?_,
    eq_spanSingleton_of_principal I⟩
  rw [eq_spanSingleton_of_principal I, h0, spanSingleton_zero] at hu
  simp [mem_zero_iff] at hu

/-- `ℤ` has class number one: its local compactified Jacobian modulo all of `ℚˣ` is at most a
point.
See more: clay-harmonic-analysis-trace-formula, §9.4, unnumbered.
Catalogue: nt-con-compactified-jacobian. -/
theorem localCompactifiedJacobian_int_top_subsingleton :
    (localCompactifiedJacobian ℤ ℚ ⊤).Subsingleton := by
  rintro _ ⟨I, ⟨-, hI⟩, rfl⟩ _ ⟨J, ⟨-, hJ⟩, rfl⟩
  obtain ⟨a, rfl⟩ := exists_eq_spanSingleton_int I hI
  obtain ⟨b, rfl⟩ := exists_eq_spanSingleton_int J hJ
  refine Quotient.sound' ⟨⟨Units.map (spanSingletonHom ℤ ℚ) (a * b⁻¹), a * b⁻¹, trivial, rfl⟩, ?_⟩
  change spanSingleton ℤ⁰ ((a * b⁻¹ : ℚˣ) : ℚ) * spanSingleton ℤ⁰ (b : ℚ) = _
  rw [spanSingleton_mul_spanSingleton, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]

/-- Modulo the trivial group the lattices `ℤ` and `2ℤ` in `ℚ` are distinct points: the
local compactified Jacobian of `ℤ` modulo `⊥` is not a point.
See more: clay-harmonic-analysis-trace-formula, §9.4, unnumbered.
Catalogue: nt-con-compactified-jacobian. -/
theorem localCompactifiedJacobian_int_bot_not_subsingleton :
    ¬ (localCompactifiedJacobian ℤ ℚ ⊥).Subsingleton := by
  intro h
  have fg : ∀ x : ℚ, (spanSingleton ℤ⁰ x : Submodule ℤ ℚ).FG := fun x => by
    rw [coe_spanSingleton]; exact Submodule.fg_span_singleton x
  obtain ⟨g, hg⟩ := Quotient.exact' (h ⟨_, ⟨fg 1, 1, mem_spanSingleton_self _ _⟩, rfl⟩
    ⟨_, ⟨fg 2, Units.mk0 2 two_ne_zero, mem_spanSingleton_self _ _⟩, rfl⟩)
  replace hg : g • spanSingleton ℤ⁰ (2 : ℚ) = spanSingleton ℤ⁰ 1 := hg
  obtain ⟨u, hu, hgu⟩ := Subgroup.mem_map.mp g.2
  have h1 : (g : (FractionalIdeal ℤ⁰ ℚ)ˣ) = 1 := by rw [← hgu, Subgroup.mem_bot.mp hu, map_one]
  rw [Subgroup.smul_def, h1, one_smul] at hg
  have hmem : (1 : ℚ) ∈ spanSingleton ℤ⁰ (2 : ℚ) := by
    rw [hg]; exact mem_spanSingleton_self _ _
  obtain ⟨z, hz⟩ := (mem_spanSingleton _).mp hmem
  rw [zsmul_eq_mul] at hz
  have hz' : z * 2 = 1 := by exact_mod_cast hz
  omega

/-- The node ring `A = {(a, b) ∈ ℤ × ℤ | a ≡ b mod 2}` inside `ℚ × ℚ`: a singular ring with two
branches, whose normalisation is `ℤ × ℤ`.
See more: clay-harmonic-analysis-trace-formula, §9.4, unnumbered.
Catalogue: nt-con-compactified-jacobian. -/
def twoBranchSubring : Subring (ℚ × ℚ) where
  carrier := {x | ∃ a b : ℤ, x = ((a : ℚ), (b : ℚ)) ∧ (2 : ℤ) ∣ a - b}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl, h⟩ ⟨c, d, rfl, h'⟩
    refine ⟨a * c, b * d, by simp, ?_⟩
    rw [show a * c - b * d = a * (c - d) + d * (a - b) by ring]
    exact dvd_add (dvd_mul_of_dvd_right h' _) (dvd_mul_of_dvd_right h _)
  one_mem' := ⟨1, 1, by simp; rfl, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl, h⟩ ⟨c, d, rfl, h'⟩
    refine ⟨a + c, b + d, by simp, ?_⟩
    rw [show a + c - (b + d) = (a - b) + (c - d) by ring]
    exact dvd_add h h'
  zero_mem' := ⟨0, 0, by simp; rfl, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl, h⟩
    refine ⟨-a, -b, by simp, ?_⟩
    rw [show -a - -b = -(a - b) by ring]
    exact h.neg_right

/-- `ℚ × ℚ` is the total ring of fractions of the node ring `A`.
See more: clay-harmonic-analysis-trace-formula, §9.4, unnumbered.
Catalogue: nt-con-compactified-jacobian. -/
instance twoBranchSubring_isLocalization : IsLocalization (twoBranchSubring)⁰ (ℚ × ℚ) := by
  refine (isLocalization_iff _ _).mpr ⟨?_, fun z => ?_, fun {x y} h => ⟨1, by rw [Subtype.ext h]⟩⟩
  · rintro ⟨⟨⟨p, q⟩, a, b, hab, -⟩, hy⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hab
    have hp : (a : ℚ) ≠ 0 := fun h0 => by
      have := (mem_nonZeroDivisors_iff_right.mp hy) ⟨(2, 0), 2, 0, by simp, by simp⟩
        (Subtype.ext (by simp [h0]))
      simpa using congrArg (fun w : twoBranchSubring => (w : ℚ × ℚ).1) this
    have hq : (b : ℚ) ≠ 0 := fun h0 => by
      have := (mem_nonZeroDivisors_iff_right.mp hy) ⟨(0, 2), 0, 2, by simp, by simp⟩
        (Subtype.ext (by simp [h0]))
      simpa using congrArg (fun w : twoBranchSubring => (w : ℚ × ℚ).2) this
    exact Prod.isUnit_iff.mpr ⟨hp.isUnit, hq.isUnit⟩
  · obtain ⟨p, r⟩ := z
    have hd : ((2 * p.den * r.den : ℤ) : ℚ) ≠ 0 := by positivity
    have hx : (((2 * p.num * r.den : ℤ) : ℚ), ((2 * r.num * p.den : ℤ) : ℚ)) ∈
        twoBranchSubring :=
      ⟨_, _, rfl, by rw [mul_assoc, mul_assoc, ← mul_sub]; exact dvd_mul_right _ _⟩
    have hy : (((2 * p.den * r.den : ℤ) : ℚ), ((2 * p.den * r.den : ℤ) : ℚ)) ∈
        twoBranchSubring := ⟨_, _, rfl, by simp⟩
    have hy0 : (⟨_, hy⟩ : twoBranchSubring) ∈ (twoBranchSubring)⁰ :=
      mem_nonZeroDivisors_iff_right.mpr fun w hw => by
        have h1 := congrArg (fun v : twoBranchSubring => (v : ℚ × ℚ).1) hw
        have h2 := congrArg (fun v : twoBranchSubring => (v : ℚ × ℚ).2) hw
        simp only [Subring.coe_mul, Prod.fst_mul, Prod.snd_mul, ZeroMemClass.coe_zero,
          Prod.fst_zero, Prod.snd_zero, mul_eq_zero, hd, or_false] at h1 h2
        exact Subtype.ext (Prod.ext h1 h2)
    refine ⟨⟨⟨_, hx⟩, ⟨_, hy0⟩⟩, ?_⟩
    change (p, r) * (_, _) = (_, _)
    rw [Prod.mk_mul_mk]
    congr 1 <;> push_cast
    · rw [← Rat.mul_den_eq_num p]; ring
    · rw [← Rat.mul_den_eq_num r]; ring

/-- The normalisation `ℤ × ℤ = A·(1, 0) + A·(0, 1)` of the node ring `A`, as a fractional ideal
of `A` in `ℚ × ℚ`.
See more: clay-harmonic-analysis-trace-formula, §9.4, unnumbered.
Catalogue: nt-con-compactified-jacobian. -/
def twoBranchNormalisation : FractionalIdeal (twoBranchSubring)⁰ (ℚ × ℚ) :=
  spanSingleton _ (1, 0) + spanSingleton _ (0, 1)

/-- The elements of the normalisation `ℤ × ℤ` of the node ring have integer coordinates.
See more: clay-harmonic-analysis-trace-formula, §9.4, unnumbered.
Catalogue: nt-con-compactified-jacobian. -/
theorem exists_eq_of_mem_twoBranchNormalisation {x : ℚ × ℚ}
    (hx : x ∈ twoBranchNormalisation) : ∃ m n : ℤ, x = ((m : ℚ), (n : ℚ)) := by
  obtain ⟨i, hi, j, hj, rfl⟩ := (mem_add _ _ _).mp hx
  obtain ⟨⟨_, a, b, rfl, -⟩, rfl⟩ := (mem_spanSingleton _).mp hi
  obtain ⟨⟨_, c, d, rfl, -⟩, rfl⟩ := (mem_spanSingleton _).mp hj
  refine ⟨a, d, ?_⟩
  rw [Subring.smul_def, Subring.smul_def, smul_eq_mul, smul_eq_mul]
  simp

/-- At the two-branch node ring `A = {(a, b) ∈ ℤ × ℤ | a ≡ b mod 2}` the local compactified
Jacobian modulo all of `(ℚ × ℚ)ˣ` is not a point: the classes of `A` and of its normalisation
`ℤ × ℤ` (not invertible over `A`) differ, since `ℤ × ℤ ≠ λA` for every unit `λ`.
See more: clay-harmonic-analysis-trace-formula, §9.4, unnumbered.
Catalogue: nt-con-compactified-jacobian. -/
theorem localCompactifiedJacobian_twoBranch_top_not_subsingleton :
    ¬ (localCompactifiedJacobian twoBranchSubring (ℚ × ℚ) ⊤).Subsingleton := by
  have fg1 : ((1 : FractionalIdeal (twoBranchSubring)⁰ (ℚ × ℚ)) :
      Submodule twoBranchSubring (ℚ × ℚ)).FG := by
    rw [coe_one, Submodule.one_eq_span]
    exact Submodule.fg_span_singleton 1
  have fgZ : (twoBranchNormalisation : Submodule twoBranchSubring (ℚ × ℚ)).FG := by
    rw [twoBranchNormalisation, coe_add, coe_spanSingleton, coe_spanSingleton]
    exact (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  have hZ : ((1 : (ℚ × ℚ)ˣ) : ℚ × ℚ) ∈ twoBranchNormalisation :=
    (mem_add _ _ _).mpr ⟨_, mem_spanSingleton_self _ _, _, mem_spanSingleton_self _ _, by simp⟩
  intro h
  obtain ⟨g, hg⟩ := Quotient.exact' (h ⟨_, ⟨fgZ, 1, hZ⟩, rfl⟩
    ⟨_, ⟨fg1, 1, one_mem_one _⟩, rfl⟩)
  replace hg : g • (1 : FractionalIdeal (twoBranchSubring)⁰ (ℚ × ℚ)) =
    twoBranchNormalisation := hg
  obtain ⟨u, -, hgu⟩ := Subgroup.mem_map.mp g.2
  rw [Subgroup.smul_def, ← hgu, Units.smul_def, smul_eq_mul, mul_one] at hg
  change spanSingleton _ (u : ℚ × ℚ) = _ at hg
  obtain ⟨m, n, hmn⟩ :=
    exists_eq_of_mem_twoBranchNormalisation (hg ▸ mem_spanSingleton_self _ _)
  have h10 : ((1 : ℚ), (0 : ℚ)) ∈ spanSingleton (twoBranchSubring)⁰ (u : ℚ × ℚ) :=
    hg ▸ (mem_add _ _ _).mpr ⟨_, mem_spanSingleton_self _ _, 0, zero_mem _, add_zero _⟩
  obtain ⟨⟨_, a, b, rfl, hab⟩, hx⟩ := (mem_spanSingleton _).mp h10
  have hn : (n : ℚ) ≠ 0 := by
    have := (Prod.isUnit_iff.mp u.isUnit).2.ne_zero
    rwa [hmn] at this
  rw [Subring.smul_def, smul_eq_mul, hmn, Prod.mk_mul_mk, Prod.mk.injEq] at hx
  obtain ⟨h1, h0⟩ := hx
  have hb : b = 0 := by exact_mod_cast (mul_eq_zero.mp h0).resolve_right hn
  have h1' : a * m = 1 := by exact_mod_cast h1
  rw [hb, sub_zero] at hab
  have := dvd_mul_of_dvd_left hab m
  rw [h1'] at this
  omega

end FractionalIdeal
