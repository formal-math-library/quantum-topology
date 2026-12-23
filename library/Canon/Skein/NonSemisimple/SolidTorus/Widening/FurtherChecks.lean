import Canon.Skein.NonSemisimple.SolidTorus

open CategoryTheory

noncomputable section

local notation "ℂ₂" => ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)

namespace FirstCohomologyClass.SolidTorusChecks

variable {X : Type*} [TopologicalSpace X] {A : Type*} [AddCommGroup A]

/-- `H₁(X; ℤ)` at the base point `x₀`, read as `π₁(X, x₀)^{ab}` written additively (Hurewicz).
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23 (auxiliary).
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
abbrev H1 (x₀ : X) : Type _ := Additive (Abelianization (FundamentalGroup X x₀))

/-- The value of `ω` on a homotopy class of loops.
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23 (auxiliary).
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
def loopValue (ω : FirstCohomologyClass X A) {x : X} (g : Path.Homotopic.Quotient x x) : A :=
  Quotient.lift (fun γ : Path x x => ω.toFun γ) (fun _ _ h => ω.homotopic h) g

/-- `loopValue` on the class of a loop is the value on the loop.
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23 (auxiliary).
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
theorem loopValue_mk (ω : FirstCohomologyClass X A) {x : X} (γ : Path x x) :
    loopValue ω (Path.Homotopic.Quotient.mk γ) = ω.toFun γ := rfl

/-- `loopValue` is additive on concatenation.
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23 (auxiliary).
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
theorem loopValue_trans (ω : FirstCohomologyClass X A) {x : X}
    (g h : Path.Homotopic.Quotient x x) :
    loopValue ω (g.trans h) = loopValue ω g + loopValue ω h := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  obtain ⟨γ', rfl⟩ := Path.Homotopic.Quotient.mk_surjective h
  rw [← Path.Homotopic.Quotient.mk_trans]
  exact ω.trans γ γ'

/-- `ω` as a homomorphism `π₁(X, x₀) → A` (written multiplicatively).
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23 (auxiliary).
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
def piOneHom (x₀ : X) (ω : FirstCohomologyClass X A) :
    FundamentalGroup X x₀ →* Multiplicative A where
  toFun g := Multiplicative.ofAdd (loopValue ω (FundamentalGroup.toPath g))
  map_one' := by
    have h := loopValue_trans ω (Path.Homotopic.Quotient.refl x₀)
      (Path.Homotopic.Quotient.refl x₀)
    rw [Path.Homotopic.Quotient.trans_refl] at h
    show Multiplicative.ofAdd (loopValue ω (Path.Homotopic.Quotient.refl x₀)) = 1
    rw [add_eq_left.1 h.symm, ofAdd_zero]
  map_mul' g h := by
    show Multiplicative.ofAdd (loopValue ω ((FundamentalGroup.toPath h).trans
      (FundamentalGroup.toPath g))) = _
    rw [loopValue_trans, ofAdd_add, mul_comm]

/-- The pairing `⟨ω, -⟩ : H₁(X) → A` of a class with `H₁ = π₁(X, x₀)^{ab}`.
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23 (auxiliary).
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
def pairing (x₀ : X) (ω : FirstCohomologyClass X A) : H1 x₀ →+ A :=
  MonoidHom.toAdditiveLeft (Abelianization.lift (piOneHom x₀ ω))

/-- The pairing on the class of a loop at `x₀` is the value on the loop.
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23 (auxiliary).
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
theorem pairing_ofMul_of (x₀ : X) (ω : FirstCohomologyClass X A)
    (g : FundamentalGroup X x₀) :
    pairing x₀ ω (Additive.ofMul (Abelianization.of g)) =
      loopValue ω (FundamentalGroup.toPath g) := by
  show Multiplicative.toAdd (Abelianization.lift (piOneHom x₀ ω) (Abelianization.of g)) = _
  rw [Abelianization.lift_apply_of]
  rfl

/-- A chosen class of paths `x₀ → x` in a path-connected space.
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23 (auxiliary).
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
def basePath [PathConnectedSpace X] (x₀ x : X) :
    FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x :=
  FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x))

/-- A class of loops at `x`, carried to `x₀` along `basePath`.
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23 (auxiliary).
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
def toBase [PathConnectedSpace X] (x₀ : X) {x : X} (g : Path.Homotopic.Quotient x x) :
    FundamentalGroup X x₀ :=
  basePath x₀ x ≫ FundamentalGroupoid.fromPath g ≫ inv (basePath x₀ x)

/-- `toBase` turns concatenation into the product.
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23 (auxiliary).
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
theorem toBase_trans [PathConnectedSpace X] (x₀ : X) {x : X}
    (g h : Path.Homotopic.Quotient x x) :
    toBase x₀ (g.trans h) = toBase x₀ h * toBase x₀ g := by
  show basePath x₀ x ≫ (FundamentalGroupoid.fromPath g ≫ FundamentalGroupoid.fromPath h) ≫
      inv (basePath x₀ x) = (basePath x₀ x ≫ FundamentalGroupoid.fromPath g ≫
      inv (basePath x₀ x)) ≫ (basePath x₀ x ≫ FundamentalGroupoid.fromPath h ≫
      inv (basePath x₀ x))
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]

/-- In `π₁^{ab}`, a conjugate is the element itself.
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23 (auxiliary).
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
theorem of_conj {G : Type*} [Group G] (r c q : G) (h : r * q = 1) :
    Abelianization.of (r * c * q) = Abelianization.of c := by
  rw [map_mul, map_mul, mul_comm (Abelianization.of r), mul_assoc, ← map_mul, h, map_one,
    mul_one]

/-- `toBase` does not see a change of base point of the loop, in `π₁^{ab}`.
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23 (auxiliary).
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
theorem of_toBase_conj [PathConnectedSpace X] (x₀ : X) {x y : X} (p : Path x y)
    (γ : Path x x) :
    Abelianization.of (toBase x₀ (Path.Homotopic.Quotient.mk ((p.symm.trans γ).trans p))) =
      Abelianization.of (toBase x₀ (Path.Homotopic.Quotient.mk γ)) := by
  set a := basePath x₀ x
  set b := basePath x₀ y
  set P : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y :=
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)
  set G : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x :=
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ)
  have hP : (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p.symm) :
      FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk x) = inv P := by
    rw [← Groupoid.inv_eq_inv]; rfl
  have key : toBase x₀ (Path.Homotopic.Quotient.mk ((p.symm.trans γ).trans p)) =
      FundamentalGroup.fromArrow (a ≫ P ≫ inv b) * toBase x₀ (Path.Homotopic.Quotient.mk γ) *
        FundamentalGroup.fromArrow (b ≫ inv P ≫ inv a) := by
    show b ≫ FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
        ((p.symm.trans γ).trans p)) ≫ inv b =
      (b ≫ inv P ≫ inv a) ≫ (a ≫ G ≫ inv a) ≫ (a ≫ P ≫ inv b)
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans]
    show b ≫ ((FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p.symm) ≫ G) ≫ P) ≫
      inv b = _
    rw [hP]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  rw [key]
  refine of_conj _ _ _ ?_
  show (b ≫ inv P ≫ inv a) ≫ (a ≫ P ≫ inv b) = 𝟙 _
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id]

/-- The class with values `h(γ)` read through `π₁^{ab}` after carrying `γ` to `x₀`.
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23.
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
def ofHom [PathConnectedSpace X] (x₀ : X) (φ : H1 x₀ →+ A) : FirstCohomologyClass X A where
  toFun γ := φ (Additive.ofMul (Abelianization.of (toBase x₀ (Path.Homotopic.Quotient.mk γ))))
  homotopic h := by rw [(Path.Homotopic.Quotient.eq).2 h]
  trans γ γ' := by
    rw [Path.Homotopic.Quotient.mk_trans, toBase_trans, map_mul, ofMul_mul, map_add, add_comm]
  conj p γ := by rw [of_toBase_conj]

/-- Two classes with the same values on every loop are equal.
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23.
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
theorem ext_toFun {ω ω' : FirstCohomologyClass X A}
    (h : ∀ {x : X} (γ : Path x x), ω.toFun γ = ω'.toFun γ) : ω = ω' := by
  obtain ⟨f, _, _, _⟩ := ω
  obtain ⟨f', _, _, _⟩ := ω'
  have hf : @f = @f' := by
    funext x γ
    exact h γ
  subst hf
  rfl

/-- The pairing on a loop carried to `x₀` is the value on the loop.
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23 (auxiliary).
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
theorem pairing_toBase [PathConnectedSpace X] (x₀ : X) (ω : FirstCohomologyClass X A) {x : X}
    (γ : Path x x) :
    pairing x₀ ω (Additive.ofMul (Abelianization.of (toBase x₀ (Path.Homotopic.Quotient.mk γ))))
      = ω.toFun γ := by
  rw [pairing_ofMul_of]
  have hs : (inv (basePath x₀ x) : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x₀) =
      FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x).symm) := by
    rw [← Groupoid.inv_eq_inv]; rfl
  show loopValue ω (basePath x₀ x ≫ FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ)
    ≫ inv (basePath x₀ x)) = _
  rw [hs, ← Category.assoc]
  show loopValue ω (((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)).trans
    (Path.Homotopic.Quotient.mk γ)).trans
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x).symm)) = _
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans, loopValue_mk]
  have hc := ω.conj (PathConnectedSpace.somePath x₀ x).symm γ
  rwa [Path.symm_symm] at hc

/-- `H¹(X; A) ≃ Hom(H₁(X; ℤ), A)` for a path-connected `X`, with `H₁ = π₁(X, x₀)^{ab}`: a class
goes to its pairing `⟨ω, -⟩`.
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23.
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
def equivHom [PathConnectedSpace X] (x₀ : X) : FirstCohomologyClass X A ≃ (H1 x₀ →+ A) where
  toFun := pairing x₀
  invFun := ofHom x₀
  left_inv ω := ext_toFun fun γ => pairing_toBase x₀ ω γ
  right_inv φ := by
    refine MonoidHom.toAdditiveLeft.symm.injective (Abelianization.hom_ext _ _ ?_)
    refine MonoidHom.ext fun g => ?_
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    show Multiplicative.ofAdd (pairing x₀ (ofHom x₀ φ) (Additive.ofMul (Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))) =
      Multiplicative.ofAdd (φ (Additive.ofMul (Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))))
    rw [pairing_ofMul_of]
    show Multiplicative.ofAdd (φ (Additive.ofMul (Abelianization.of
      (toBase x₀ (Path.Homotopic.Quotient.mk γ))))) = _
    congr 3
    set a := basePath x₀ x₀
    show Abelianization.of (FundamentalGroup.fromArrow (inv a) *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) *
        FundamentalGroup.fromArrow a) = _
    refine of_conj _ _ _ ?_
    show a ≫ inv a = 𝟙 _
    exact IsIso.hom_inv_id a

/-- Under `equivHom`, `holonomy ω` corresponds to `h ↦ e^{π√−1 ⟨ω, h⟩}`: it is `expPiIHom`
after the pairing of `ω`.
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23.
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
theorem equivHom_holonomy [PathConnectedSpace X] (x₀ : X) (ω : FirstCohomologyClass X ℂ₂) :
    equivHom x₀ ω.holonomy = QuantumSl2.expPiIHom.comp (equivHom x₀ ω) := by
  refine MonoidHom.toAdditiveLeft.symm.injective (Abelianization.hom_ext _ _ ?_)
  refine MonoidHom.ext fun g => ?_
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  show Multiplicative.ofAdd (pairing x₀ ω.holonomy (Additive.ofMul (Abelianization.of
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))) =
    Multiplicative.ofAdd (QuantumSl2.expPiIHom (pairing x₀ ω (Additive.ofMul (Abelianization.of
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))))
  rw [pairing_ofMul_of, pairing_ofMul_of]
  rfl

/-- Under `equivHom`, `holonomy ω` is `h ↦ e^{π√−1 ⟨ω, h⟩}`: for every `h ∈ H₁(X)` and every
`z ∈ ℂ` lifting `⟨ω, h⟩ ∈ ℂ/2ℤ`, the value of `holonomy ω` at `h` is `e^{π√−1 z}`.
See more: bcgp-non-semisimple-tqft, §6.7, unnumbered, prose preceding Theorem 6.23.
Catalogue: qt-def-homomorphism-associated-to-a-c-2z-cohomology-class. -/
theorem equivHom_holonomy_apply [PathConnectedSpace X] (x₀ : X)
    (ω : FirstCohomologyClass X ℂ₂) (h : H1 x₀) (z : ℂ) (hz : (z : ℂ₂) = equivHom x₀ ω h) :
    ((Additive.toMul (equivHom x₀ ω.holonomy h) : ℂˣ) : ℂ) =
      Complex.exp (Real.pi * Complex.I * z) := by
  rw [equivHom_holonomy, AddMonoidHom.comp_apply, ← hz]
  rfl

/-- For a path-connected `X`, `ω` is irrational iff `⟨ω, x⟩ ∉ ℤ/2ℤ` for every `x ≠ 0` in
`H₁(X; ℤ) = π₁(X, x₀)^{ab}`.
See more: bcgp-non-semisimple-tqft, §6.4, unnumbered.
Catalogue: qt-def-irrational-cohomology-class. -/
theorem isIrrational_iff [PathConnectedSpace X] (x₀ : X) (ω : FirstCohomologyClass X ℂ₂) :
    ω.IsIrrational ↔ ∀ h : H1 x₀, h ≠ 0 →
      equivHom x₀ ω h ∉ Set.range (fun n : ℤ => ((n : ℂ) : ℂ₂)) := by
  constructor
  · intro hω h hne hint
    obtain ⟨c, rfl⟩ := Additive.ofMul.surjective h
    obtain ⟨g, rfl⟩ : ∃ g, Abelianization.of g = c := QuotientGroup.mk_surjective c
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    refine hne ?_
    change pairing x₀ ω _ ∈ _ at hint
    rw [pairing_ofMul_of] at hint
    have h1 := hω x₀ γ hint
    exact congrArg Additive.ofMul h1
  · intro H x γ hint
    have h0 : Abelianization.of (toBase x₀ (Path.Homotopic.Quotient.mk γ)) = 1 := by
      by_contra hne
      refine H _ (fun h => hne (Additive.ofMul.injective h)) ?_
      show pairing x₀ ω _ ∈ _
      rwa [pairing_toBase]
    have h1 := congrArg
      (Abelianization.map (asIso (basePath x₀ x)).conj.toMonoidHom) h0
    rw [Abelianization.map_of, map_one] at h1
    rw [← h1]
    congr 1
    show _ = inv (basePath x₀ x) ≫ (basePath x₀ x ≫ _ ≫ inv (basePath x₀ x)) ≫ basePath x₀ x
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]

end FirstCohomologyClass.SolidTorusChecks
