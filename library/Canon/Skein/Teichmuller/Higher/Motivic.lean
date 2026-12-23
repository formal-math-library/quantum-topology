import Canon.RingTheory.KTheory.Bloch
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic

open MvPolynomial TensorProduct Additive groupHomology CategoryTheory AddCommGroup
open scoped MatrixGroups commutatorElement

noncomputable section

namespace HigherTeichmuller

/-- The field `ℚ((𝔸^{(n+1)×n})^k)` of rational functions of `k` generic `(n+1) × n` matrices
`X_a = (X (a, i, j))`, whose `SL_{n+1} × Uₙ^k`-invariants are `ℚ(Conf_k(A_{SL_{n+1}}))`.
See more: fock-goncharov-moduli-local-systems, p. 211, prose.
Catalogue: qt-not-the-field-f-g-k-of-rational-functions-on-conf-k-a. -/
abbrev AffineFlagTupleField (n k : ℕ) : Type :=
  FractionRing (MvPolynomial (Fin k × Fin (n + 1) × Fin n) ℚ)

/-- The substitution `X_a ↦ g X_a u_a` of the left action of `g` and the right action of `(u_a)`.
See more: fock-goncharov-moduli-local-systems, p. 211, prose.
Catalogue: qt-not-the-field-f-g-k-of-rational-functions-on-conf-k-a. -/
noncomputable def affineFlagSubst {n k : ℕ} (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (u : Fin k → Matrix (Fin n) (Fin n) ℚ) :
    MvPolynomial (Fin k × Fin (n + 1) × Fin n) ℚ →ₐ[ℚ]
      MvPolynomial (Fin k × Fin (n + 1) × Fin n) ℚ :=
  aeval fun v => ∑ l : Fin (n + 1), ∑ r : Fin n, C (g v.2.1 l) * X (v.1, l, r) * C (u v.1 r v.2.2)

/-- `f = p / q` is a rational function on `Conf_k(A)`: `p(gXu) q(X) = p(X) q(gXu)` for every
`g ∈ SL_{n+1}(ℚ)` and every tuple `u` of upper unitriangular matrices.
See more: fock-goncharov-moduli-local-systems, p. 211, prose.
Catalogue: qt-not-the-field-f-g-k-of-rational-functions-on-conf-k-a. -/
noncomputable def IsAffineFlagConfigurationFunction {n k : ℕ} (f : AffineFlagTupleField n k) :
    Prop :=
  ∃ p q : MvPolynomial (Fin k × Fin (n + 1) × Fin n) ℚ, q ≠ 0 ∧
    f = algebraMap _ _ p / algebraMap _ _ q ∧
    ∀ (g : SL(n + 1, ℚ)) (u : Fin k → Matrix (Fin n) (Fin n) ℚ),
      (∀ a i j, j < i → u a i j = 0) → (∀ a i, u a i i = 1) →
        affineFlagSubst (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) u p * q =
          p * affineFlagSubst (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) u q

/-- `F_{G,k} = ℚ(Conf_k(A))` for `G = SL_{n+1}`: the subfield of invariant rational functions.
See more: fock-goncharov-moduli-local-systems, p. 211, prose.
Catalogue: qt-not-the-field-f-g-k-of-rational-functions-on-conf-k-a. -/
def affineFlagConfigurationField (n k : ℕ) : Subfield (AffineFlagTupleField n k) :=
  Subfield.closure {f | IsAffineFlagConfigurationFunction f}

/-- The face map `sᵢ^*`, pulling a function of `k` flags back along forgetting the `i`-th of
`k + 1`.
See more: fock-goncharov-moduli-local-systems, p. 211, prose, restating Lemma 15.1.
Catalogue: qt-def-the-cocycle-c-u-c3-u-c4-u-representing-the-class-c-2-m. -/
noncomputable def affineFlagFace {n k : ℕ} (i : Fin (k + 1)) :
    AffineFlagTupleField n k →+* AffineFlagTupleField n (k + 1) :=
  IsFractionRing.map (A := MvPolynomial (Fin k × Fin (n + 1) × Fin n) ℚ)
    (B := MvPolynomial (Fin (k + 1) × Fin (n + 1) × Fin n) ℚ)
    (j := (rename (R := ℚ) (Prod.map i.succAbove (id : Fin (n + 1) × Fin n → _))).toRingHom) (by
    exact rename_injective _
      ((Fin.succAbove_right_injective (p := i)).prodMap Function.injective_id))

/-- The face map `sᵢ^* : F_{G,k} → F_{G,k+1}` between the configuration fields, the restriction
of `affineFlagFace`.
See more: fock-goncharov-moduli-local-systems, p. 211, prose, restating Lemma 15.1.
Catalogue: qt-def-the-cocycle-c-u-c3-u-c4-u-representing-the-class-c-2-m. -/
noncomputable def affineFlagConfigurationFace {n k : ℕ} (i : Fin (k + 1)) :
    affineFlagConfigurationField n k →+* affineFlagConfigurationField n (k + 1) :=
  ((affineFlagFace i).comp (affineFlagConfigurationField n k).subtype).codRestrict
    (affineFlagConfigurationField n (k + 1)) fun f => id <| by
    set e := Prod.map i.succAbove (id : Fin (n + 1) × Fin n → _)
    have he : Function.Injective (rename (R := ℚ) e) :=
      rename_injective _ ((Fin.succAbove_right_injective (p := i)).prodMap Function.injective_id)
    have hface : ∀ p : MvPolynomial (Fin k × Fin (n + 1) × Fin n) ℚ,
        affineFlagFace i (algebraMap _ (AffineFlagTupleField n k) p) =
          algebraMap (MvPolynomial (Fin (k + 1) × Fin (n + 1) × Fin n) ℚ)
            (AffineFlagTupleField n (k + 1)) (rename e p) := fun p => by
      rw [affineFlagFace]; exact IsLocalization.map_eq _ _
    suffices hsub : affineFlagConfigurationField n k ≤
        (affineFlagConfigurationField n (k + 1)).comap (affineFlagFace i) from hsub f.2
    refine Subfield.closure_le.2 ?_
    rintro x ⟨p, q, hq, rfl, hinv⟩
    refine Subfield.subset_closure ⟨rename e p, rename e q, (map_ne_zero_iff _ he).2 hq,
      by rw [map_div₀, hface, hface], fun g u hl hd => ?_⟩
    have hcomm : (affineFlagSubst (g : Matrix _ _ ℚ) u).comp (rename e) =
        (rename e).comp (affineFlagSubst (g : Matrix _ _ ℚ) (u ∘ i.succAbove)) :=
      MvPolynomial.algHom_ext fun x => by
        obtain ⟨j, a, b⟩ := x
        simp only [affineFlagSubst, AlgHom.comp_apply, rename_X, aeval_X, map_sum, map_mul,
          rename_C, e, Prod.map_apply, id_eq, Function.comp_apply]
    have h := hinv g (u ∘ i.succAbove) (fun a => hl (i.succAbove a)) fun a => hd (i.succAbove a)
    have h1 := fun r => AlgHom.congr_fun hcomm r
    simp only [AlgHom.comp_apply] at h1
    rw [h1, h1, ← map_mul, h, map_mul]

/-- The map `ℤ[K* - {1}] → ℤ[L* - {1}]`, `{x} ↦ {f x}`, induced by a field homomorphism on the
free group of the Bloch complex.
See more: fock-goncharov-moduli-local-systems, p. 211, prose, restating Lemma 15.1.
Catalogue: qt-def-the-cocycle-c-u-c3-u-c4-u-representing-the-class-c-2-m. -/
noncomputable def blochFreeMap {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    ({x : Kˣ // x ≠ 1} →₀ ℤ) →+ ({y : Lˣ // y ≠ 1} →₀ ℤ) :=
  Finsupp.liftAddHom fun x => zmultiplesHom _ (BlochGroup.freeSymbol (f ((x : Kˣ) : K)))

/-- The map `Λ²K* → Λ²L*`, `a ∧ b ↦ f(a) ∧ f(b)`, induced by a field homomorphism.
See more: fock-goncharov-moduli-local-systems, p. 211, prose, restating Lemma 15.1.
Catalogue: qt-def-the-cocycle-c-u-c3-u-c4-u-representing-the-class-c-2-m. -/
noncomputable def exteriorSquareUnitsMap {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    ExteriorSquare (Additive Kˣ) →+ ExteriorSquare (Additive Lˣ) :=
  QuotientAddGroup.map _ _
    (TensorProduct.map (MonoidHom.toAdditive (Units.map f.toMonoidHom)).toIntLinearMap
      (MonoidHom.toAdditive (Units.map f.toMonoidHom)).toIntLinearMap).toAddMonoidHom <|
    (AddSubgroup.closure_le _).2 <| by
      rintro _ ⟨a, b, rfl⟩
      simp only [SetLike.mem_coe, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, map_add,
        TensorProduct.map_tmul]
      exact AddSubgroup.subset_closure ⟨_, _, rfl⟩

/-- The pre-cocycle `(C3_U, C4_U)` for `G = SL_{n+1}`: a representative `c3 ∈ Λ²F*_{G,3}` of
`C3_U` and a representative `c4 ∈ ℤ[F*_{G,4} - {1}]` of `C4_U ∈ B₂(F_{G,4})`, subject to
conditions i) and ii) of Lemma 15.1 only, both stated in the configuration fields `F_{G,5}` and
`F_{G,4}` through the restricted face maps. Condition iii) `Res(C3_U) = 0` is NOT imposed: the
tame symbols exist (`Valuation.tameSymbol`, `AlgebraicGeometry.Scheme.tameSymbol`), but no model
of `Conf_3(A)` whose function field is `F_{G,3}` is available to name its divisors. This is
therefore the (i)+(ii) pre-cocycle, strictly wider than Goncharov's cocycle `C•_U`.
See more: fock-goncharov-moduli-local-systems, p. 211, prose, restating Lemma 15.1.
Catalogue: qt-def-the-cocycle-c-u-c3-u-c4-u-representing-the-class-c-2-m. -/
structure AffineFlagPreCocycle (n : ℕ) where
  /-- A representative of `C3_U ∈ Λ²F*_{G,3}`. -/
  c3 : ExteriorSquare (Additive (affineFlagConfigurationField n 3)ˣ)
  /-- A representative of `C4_U ∈ B₂(F_{G,4})` in `ℤ[F*_{G,4} - {1}]`. -/
  c4 : {x : (affineFlagConfigurationField n 4)ˣ // x ≠ 1} →₀ ℤ
  /-- i) `Σᵢ (-1)^{i-1} (s⁵ᵢ)^* C4_U = 0` in `B₂(F_{G,5}) ⊗ ℚ`. -/
  five : ∃ N : ℕ, 0 < N ∧ N • ∑ i : Fin 5, ((-1 : ℤ) ^ (i : ℕ)) •
    blochFreeMap (affineFlagConfigurationFace i) c4 ∈
      BlochGroup.fiveTermRelations (affineFlagConfigurationField n 5)
  /-- ii) `Σᵢ (-1)^{i-1} (s⁴ᵢ)^* C3_U = δ C4_U` in `Λ²F*_{G,4} ⊗ ℚ`. -/
  wedge : (∑ i : Fin 4, ((-1 : ℤ) ^ (i : ℕ)) •
      exteriorSquareUnitsMap (affineFlagConfigurationFace i) c3) ⊗ₜ[ℤ] (1 : ℚ) =
    BlochGroup.delta (QuotientAddGroup.mk c4 : BlochGroup (affineFlagConfigurationField n 4))

variable {F : Type} [Field F]

/-- The diagonal matrix with `a` in position `i` and `1` elsewhere.
See more: fock-goncharov-moduli-local-systems, §15.1, unnumbered.
Catalogue: qt-con-the-map-g-h2-g-f-k2-f-from-the-adjoint-representation. -/
noncomputable def diagUnit {n : ℕ} (i : Fin n) (a : Fˣ) : GL (Fin n) F :=
  Units.map (Matrix.diagonalRingHom (Fin n) F).toMonoidHom
    ((MulEquiv.piUnits).symm (Pi.mulSingle i a))

/-- The torus chain `[x|y] - [y|x]`, a 2-cycle when `x` and `y` commute.
See more: fock-goncharov-moduli-local-systems, §15.1, unnumbered.
Catalogue: qt-con-the-map-g-h2-g-f-k2-f-from-the-adjoint-representation. -/
noncomputable def torusChain {Γ : Type} (x y : Γ) : Γ × Γ →₀ ℤ :=
  Finsupp.single (x, y) 1 - Finsupp.single (y, x) 1

/-- The maps `πₙ : H₂(GLₙ(F); ℤ) → K₂(F)` (Suslin): `πₙ` sends the torus class of
`(diag_i(a), diag_j(b))` to `{a, b}` for `i ≠ j` and to `0` for `i = j`, so it kills `H₂(GL₁)`
and is compatible with stabilisation. Existence is Suslin's theorem; uniqueness holds for
infinite `F`.
See more: fock-goncharov-moduli-local-systems, §15.1, unnumbered.
Catalogue: qt-con-the-map-g-h2-g-f-k2-f-from-the-adjoint-representation. -/
structure SuslinH2ToK2 (F : Type) [Field F] where
  /-- The map `πₙ`. -/
  toHom : ∀ n : ℕ, H2 (Rep.trivial ℤ (GL (Fin n) F) ℤ) →+ MilnorK2 F
  /-- For `i ≠ j`, `πₙ` sends the torus class of `(diag_i(a), diag_j(b))` to `{a, b}`. -/
  torus_ne : ∀ (n : ℕ) (i j : Fin n), i ≠ j → ∀ (a b : Fˣ)
      (z : cycles₂ (Rep.trivial ℤ (GL (Fin n) F) ℤ)),
    (z : GL (Fin n) F × GL (Fin n) F →₀ ℤ) = torusChain (diagUnit i a) (diagUnit j b) →
      toHom n (H2π _ z) = MilnorK2.symbol (ofMul a) (ofMul b)
  /-- `πₙ` sends the torus class of `(diag_i(a), diag_i(b))` to `0`. -/
  torus_eq : ∀ (n : ℕ) (i : Fin n) (a b : Fˣ)
      (z : cycles₂ (Rep.trivial ℤ (GL (Fin n) F) ℤ)),
    (z : GL (Fin n) F × GL (Fin n) F →₀ ℤ) = torusChain (diagUnit i a) (diagUnit i b) →
      toHom n (H2π _ z) = 0

/-- `π_{Γ,V} = π_N ∘ ρ_* : H₂(Γ) → K₂(F)` for a representation `ρ : Γ → GL_N(F)`.
See more: fock-goncharov-moduli-local-systems, §15.1, unnumbered.
Catalogue: qt-con-the-map-g-h2-g-f-k2-f-from-the-adjoint-representation. -/
noncomputable def SuslinH2ToK2.ofRep (π : SuslinH2ToK2 F) {Γ : Type} [Group Γ] {N : ℕ}
    (ρ : Γ →* GL (Fin N) F) : H2 (Rep.trivial ℤ Γ ℤ) →+ MilnorK2 F :=
  let φ : Rep.trivial ℤ Γ ℤ ⟶ Rep.res ρ (Rep.trivial ℤ (GL (Fin N) F) ℤ) :=
    Rep.ofHom ⟨LinearMap.id, fun _ => LinearMap.ext fun _ => rfl⟩
  (π.toHom N).comp (groupHomology.map ρ φ 2).hom.toAddMonoidHom

variable {m : ℕ} (G : Subgroup (GL (Fin m) F)) (𝔤 : Submodule F (Matrix (Fin m) (Fin m) F))
  (h𝔤 : ∀ g ∈ G, ∀ X ∈ 𝔤,
    (g : Matrix (Fin m) (Fin m) F) * X * ((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) ∈ 𝔤)

/-- The conjugation representation `Ad(g) X = g X g⁻¹` of `G` on the supplied subspace `𝔤`, the
representation behind `π_{G,𝔤}`. It is the source's adjoint representation of `G` only when
`𝔤 = Lie(G)`; here `𝔤` is any conjugation-stable subspace of `𝔤𝔩ₘ(F)`.
See more: fock-goncharov-moduli-local-systems, §15.1, unnumbered.
Catalogue: qt-con-the-map-g-h2-g-f-k2-f-from-the-adjoint-representation. -/
noncomputable def adjointRepresentation : G →* Module.End F 𝔤 where
  toFun g := ((LinearMap.mulLeft F ((g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) ∘ₗ
    LinearMap.mulRight F (((g : GL (Fin m) F)⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F)) ∘ₗ
      𝔤.subtype).codRestrict 𝔤 fun X => by
        simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply, mul_assoc] using h𝔤 g g.2 X X.2
  map_one' := LinearMap.ext fun X => Subtype.ext (by
    simp only [OneMemClass.coe_one, inv_one, Units.val_one, LinearMap.codRestrict_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, mul_one, one_mul, Module.End.one_apply])
  map_mul' g h := LinearMap.ext fun X => Subtype.ext (by
    simp only [Subgroup.coe_mul, mul_inv_rev, Units.val_mul, LinearMap.codRestrict_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, Module.End.mul_apply, mul_assoc])

/-- `π_{G,𝔤} : H₂(G(F)) → K₂(F)`, through the conjugation representation on `𝔤` written in the
basis `Module.finBasis F 𝔤`. It is the source's `π_G` only when `𝔤 = Lie(G)` (for `𝔤 = ⊥` it
is `0`).
See more: fock-goncharov-moduli-local-systems, §15.1, unnumbered.
Catalogue: qt-con-the-map-g-h2-g-f-k2-f-from-the-adjoint-representation. -/
noncomputable def SuslinH2ToK2.adjoint (π : SuslinH2ToK2 F) :
    H2 (Rep.trivial ℤ G ℤ) →+ MilnorK2 F :=
  π.ofRep ((Units.map
    (LinearMap.toMatrixAlgEquiv (Module.finBasis F 𝔤)).toRingEquiv.toMonoidHom).comp
      (adjointRepresentation G 𝔤 h𝔤).toHomUnits)

/-- The summand `[x|y] - [y|x] - [⁅x,y⁆|yx] + [p|⁅x,y⁆]` of the fundamental cycle.
See more: fock-goncharov-moduli-local-systems, Definition 15.1.
Catalogue: qt-def-k2-invariant-of-a-flat-g-bundle-local-system. -/
noncomputable def surfaceChainTerm {Γ : Type} [Group Γ] (x y p : Γ) : Γ × Γ →₀ ℤ :=
  torusChain x y - Finsupp.single (⁅x, y⁆, y * x) 1 + Finsupp.single (p, ⁅x, y⁆) 1

/-- `ρ_*[S]`: the Hopf cycle of `∏ ⁅xᵢ, yᵢ⁆ = 1`, with `pᵢ = ⁅x₁, y₁⁆ ⋯ ⁅x_{i-1}, y_{i-1}⁆`.
See more: fock-goncharov-moduli-local-systems, Definition 15.1.
Catalogue: qt-def-k2-invariant-of-a-flat-g-bundle-local-system. -/
noncomputable def surfaceFundamentalClass {Γ : Type} [Group Γ] {g : ℕ} (t : Fin g → Γ × Γ)
    (ht : (List.ofFn fun i => ⁅(t i).1, (t i).2⁆).prod = 1) : H2 (Rep.trivial ℤ Γ ℤ) :=
  H2π _ ⟨∑ i : Fin g, surfaceChainTerm (t i).1 (t i).2
      ((List.ofFn fun j => ⁅(t j).1, (t j).2⁆).take i).prod, by
    set L := List.ofFn fun j => ⁅(t j).1, (t j).2⁆ with hLdef
    have hd : ∀ x y p : Γ,
        ConcreteCategory.hom (d₂₁ (Rep.trivial ℤ Γ ℤ)) (surfaceChainTerm x y p) =
          Finsupp.single p 1 - Finsupp.single (p * ⁅x, y⁆) 1 := by
      intro x y p
      have h : ⁅x, y⁆ * (y * x) = x * y := by rw [commutatorElement_def]; group
      have hs : ∀ a b : Γ,
          ConcreteCategory.hom (d₂₁ (Rep.trivial ℤ Γ ℤ)) (Finsupp.single (a, b) 1) =
            Finsupp.single b 1 - Finsupp.single (a * b) 1 + Finsupp.single a 1 := fun a b => by
        erw [d₂₁_single]; rfl
      simp only [surfaceChainTerm, torusChain, map_add, map_sub, hs, h]
      abel
    have hlen : L.length = g := by simp only [L, List.length_ofFn]
    have hL : ∀ i : Fin g, (L.take i).prod * ⁅(t i).1, (t i).2⁆ = (L.take (i + 1)).prod := by
      intro i
      rw [List.prod_take_succ L i (by simp only [hlen, Fin.is_lt])]
      simp only [L, List.getElem_ofFn]
    have hsum := Fin.sum_univ_eq_sum_range
      (fun i => Finsupp.single (L.take i).prod (1 : ℤ) - Finsupp.single (L.take (i + 1)).prod 1) g
    show ConcreteCategory.hom (d₂₁ _) _ = 0
    simp only [map_sum, hd, hL] at hsum ⊢
    rw [hsum, Finset.sum_range_sub', List.take_zero, List.prod_nil,
      List.take_of_length_le (by simp only [hlen, le_refl]), ht, sub_self]⟩

/-- The K₂-invariant `w_ρ = π_{G,𝔤}(ρ_*[S]) ∈ K₂(F)` of `ρ : π₁(S) → G(F)`, `ρ(aᵢ) = xᵢ`,
`ρ(bᵢ) = yᵢ`.
See more: fock-goncharov-moduli-local-systems, Definition 15.1.
Catalogue: qt-def-k2-invariant-of-a-flat-g-bundle-local-system. -/
noncomputable def k2Invariant (π : SuslinH2ToK2 F) {g : ℕ} (t : Fin g → G × G)
    (ht : (List.ofFn fun i => ⁅(t i).1, (t i).2⁆).prod = 1) : MilnorK2 F :=
  π.adjoint G 𝔤 h𝔤 (surfaceFundamentalClass t ht)

/-- The motivic Weil–Petersson 2-form `Ω = d log w_ρ ∈ Ω²_{F/k}` of a family `ρ` of `G`-local
systems parametrised by `F` (for the tautological `ρ` over `F = ℚ(L_{G,S})`, this is `Ω_{G,S}`).
See more: fock-goncharov-moduli-local-systems, §15.1, unnumbered.
Catalogue: qt-con-motivic-weil-petersson-2-form-on-the-moduli-space-of-local-s. -/
noncomputable def motivicWeilPeterssonForm (k : Type*) [Field k] [Algebra k F]
    (π : SuslinH2ToK2 F) {g : ℕ} (t : Fin g → G × G)
    (ht : (List.ofFn fun i => ⁅(t i).1, (t i).2⁆).prod = 1) : ⋀[F]^2 Ω[F⁄k] :=
  MilnorK2.regulator k F (k2Invariant G 𝔤 h𝔤 π t ht)

end HigherTeichmuller

end
