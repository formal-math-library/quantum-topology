import Canon.QT.Witnesses.Topology.Knot.Kontsevich.IntegralCarriers.EvenPairing

noncomputable section

namespace KontsevichCarriers

section Super

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [DirectSum.Decomposition 𝓛]

/-- For an even form `B` there is exactly one pairing `P` of `S(𝔤)` with `P(1, 1) = 1`,
`P(1, y t) = 0` and `P(x s, t) = P(s, ∂_x t)`, `∂_x` the contraction by `B(x, ·)`. -/
def superPairingStatement (B : LinearMap.BilinForm k L) : Prop :=
  (∀ (p q : ZMod 2) (x y : L), x ∈ 𝓛 p → y ∈ 𝓛 q → p ≠ q → B x y = 0) →
    ∃! P : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛 →ₗ[k] k,
      P 1 1 = 1 ∧ (∀ y t, P 1 (superSymι 𝓛 y * t) = 0) ∧
      ∀ (p : ZMod 2) (x : L), x ∈ 𝓛 p → ∀ D, IsContraction B p x D →
        ∀ s t, P (superSymι 𝓛 x * s) t = P s (D t)

/-- For an even form `B`, supersymmetric (`B(x, y) = (-1)^(p q) B(y, x)`) and invariant
(`B([x, y], z) = B(x, [y, z])`), a pairing `P` with `P(1, 1) = 1`, `P(1, y t) = 0` and
`P(x s, t) = P(s, ∂_x t)` vanishes on the coinvariant relations against the invariants.
False in general: refuted on `gl(1|1)`. -/
def superPairingMetricStatement (g : LieSuperalgebra 𝓛) (B : LinearMap.BilinForm k L) : Prop :=
  (∀ (p q : ZMod 2) (x y : L), x ∈ 𝓛 p → y ∈ 𝓛 q → p ≠ q → B x y = 0) →
  (∀ (p q : ZMod 2) (x y : L), x ∈ 𝓛 p → y ∈ 𝓛 q → B x y = (-1 : k) ^ (p.val * q.val) * B y x) →
  (∀ x y z : L, B (g.bracket x y) z = B x (g.bracket y z)) →
    ∀ P : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛 →ₗ[k] k,
      (P 1 1 = 1 ∧ (∀ y t, P 1 (superSymι 𝓛 y * t) = 0) ∧
        ∀ (p : ZMod 2) (x : L), x ∈ 𝓛 p → ∀ D, IsContraction B p x D →
          ∀ s t, P (superSymι 𝓛 x * s) t = P s (D t)) →
        ∀ s ∈ superCoinvariantRel g, ∀ t ∈ superInvariants g, P s t = 0

end Super

section Even

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L]
  (𝓛 : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition 𝓛]

/-- For a purely even `𝔤`, every pairing of `S(𝔤)` with the three properties of
`superPairingStatement` is `LieAlgebra.symmetricPairing b B` read through `S(𝔤) ≃ ℂ[Xᵢ]`,
first slot to first slot: `P u v = symmetricPairing b B (e u) (e v)`. -/
def evenPairingStatement (b : Module.Basis ι ℂ L) (B : LinearMap.BilinForm ℂ L) : Prop :=
  𝓛 1 = ⊥ → ∃ e : SuperSymmetricAlgebra 𝓛 ≃ₐ[ℂ] MvPolynomial ι ℂ,
    (∀ i, e (superSymι 𝓛 (b i)) = MvPolynomial.X i) ∧
    ∀ P : SuperSymmetricAlgebra 𝓛 →ₗ[ℂ] SuperSymmetricAlgebra 𝓛 →ₗ[ℂ] ℂ,
      P 1 1 = 1 → (∀ y t, P 1 (superSymι 𝓛 y * t) = 0) →
      (∀ (p : ZMod 2) (x : L), x ∈ 𝓛 p → ∀ D, IsContraction B p x D →
        ∀ s t, P (superSymι 𝓛 x * s) t = P s (D t)) →
      ∀ u v, P u v = LieAlgebra.symmetricPairing b B (e u) (e v)

end Even

end KontsevichCarriers

end

noncomputable section

namespace KontsevichCarriers

namespace SuperSymmetricAlgebra

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [DirectSum.Decomposition 𝓛]

variable {B : LinearMap.BilinForm k L}

/-- The contraction operators as a linear map into the opposite ring of `End(S(L))`. -/
def contractionOpp (hB : IsEvenForm 𝓛 B) :
    L →ₗ[k] (Module.End k (SuperSymmetricAlgebra 𝓛))ᵐᵒᵖ where
  toFun x := MulOpposite.op (contractionOp hB x)
  map_add' x y := by rw [map_add, MulOpposite.op_add]
  map_smul' c x := by rw [map_smul, MulOpposite.op_smul, RingHom.id_apply]

/-- The contraction operators of homogeneous vectors supercommute in the opposite ring. -/
theorem contractionOpp_supercomm (hB : IsEvenForm 𝓛 B) (i j : ZMod 2) (x y : L) (hx : x ∈ 𝓛 i)
    (hy : y ∈ 𝓛 j) : contractionOpp hB x * contractionOpp hB y =
      (-1 : k) ^ (i.val * j.val) • (contractionOpp hB y * contractionOpp hB x) := by
  simp only [contractionOpp, LinearMap.coe_mk, AddHom.coe_mk, ← MulOpposite.op_mul,
    ← MulOpposite.op_smul]
  congr 1
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    contraction_supercomm hB hy hx (isContraction_contractionOp hB hy)
      (isContraction_contractionOp hB hx), mul_comm j.val]

/-- The algebra map `S(L) → End(S(L))ᵐᵒᵖ`, `ι x ↦ ∂_x`. -/
def contractionAlg (hB : IsEvenForm 𝓛 B) :
    SuperSymmetricAlgebra 𝓛 →ₐ[k] (Module.End k (SuperSymmetricAlgebra 𝓛))ᵐᵒᵖ :=
  lift (A := (Module.End k (SuperSymmetricAlgebra 𝓛))ᵐᵒᵖ) (contractionOpp hB)
    (contractionOpp_supercomm hB)

/-- `∂_{ι x}` is the contraction operator of `x`. -/
theorem contractionAlg_ι (hB : IsEvenForm 𝓛 B) (x : L) :
    (contractionAlg hB (superSymι 𝓛 x)).unop = contractionOp hB x := by
  rw [contractionAlg, lift_ι]
  rfl

/-- `∂_{ι x s} = ∂_s ∘ ∂_x`. -/
theorem contractionAlg_ι_mul (hB : IsEvenForm 𝓛 B) (x : L) (s : SuperSymmetricAlgebra 𝓛) :
    (contractionAlg hB (superSymι 𝓛 x * s)).unop =
      (contractionAlg hB s).unop ∘ₗ contractionOp hB x := by
  rw [map_mul, MulOpposite.unop_mul, contractionAlg_ι, Module.End.mul_eq_comp]

variable (B) in
/-- The pairing `P(s, t) = ε(∂_s t)` of `S(L)` by the even form `B`. -/
def pairing (hB : IsEvenForm 𝓛 B) :
    SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛 →ₗ[k] k :=
  LinearMap.mk₂ k (fun s t => counit 𝓛 ((contractionAlg hB s).unop t))
    (fun s₁ s₂ t => by simp) (fun c s t => by simp) (fun s t₁ t₂ => by simp)
    (fun c s t => by simp)

/-- The value of the pairing. -/
theorem pairing_apply (hB : IsEvenForm 𝓛 B) (s t : SuperSymmetricAlgebra 𝓛) :
    pairing B hB s t = counit 𝓛 ((contractionAlg hB s).unop t) := rfl

/-- `P(1, t) = ε(t)`. -/
theorem pairing_one (hB : IsEvenForm 𝓛 B) (t : SuperSymmetricAlgebra 𝓛) :
    pairing B hB 1 t = counit 𝓛 t := by
  rw [pairing_apply, map_one, MulOpposite.unop_one, Module.End.one_apply]

/-- `P(x s, t) = P(s, ∂_x t)` for the contraction operator of any vector `x`. -/
theorem pairing_ι_mul (hB : IsEvenForm 𝓛 B) (x : L) (s t : SuperSymmetricAlgebra 𝓛) :
    pairing B hB (superSymι 𝓛 x * s) t = pairing B hB s (contractionOp hB x t) := by
  rw [pairing_apply, pairing_apply, contractionAlg_ι_mul, LinearMap.comp_apply]

/-- The pairing of an even form exists and is unique, at the header's type. -/
theorem superPairingStatement_holds (B : LinearMap.BilinForm k L) :
    superPairingStatement (𝓛 := 𝓛) B := by
  intro hB
  change IsEvenForm 𝓛 B at hB
  refine ⟨pairing B hB, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [pairing_one, map_one]
  · intro y t
    rw [pairing_one, counit_ι_mul]
  · intro p x hx D hD s t
    rw [pairing_ι_mul, isContraction_unique (isContraction_contractionOp hB hx) hD]
  · rintro P ⟨h1, h2, h3⟩
    refine linearMap_eq ?_ fun q y hy s hs => LinearMap.ext fun t => ?_
    · refine linearMap_eq ?_ fun q y hy t _ => ?_
      · rw [h1, pairing_one, map_one]
      · rw [h2, pairing_one, counit_ι_mul]
    · rw [h3 q y hy _ (isContraction_contractionOp hB hy), hs, pairing_ι_mul]

/-- The pairing of two products of two homogeneous generators. -/
theorem pairing_ι_mul_ι (hB : IsEvenForm 𝓛 B) {p q r s : ZMod 2} {x y z w : L}
    (hx : x ∈ 𝓛 p) (hy : y ∈ 𝓛 q) (hz : z ∈ 𝓛 r) (hw : w ∈ 𝓛 s) :
    pairing B hB (superSymι 𝓛 x * superSymι 𝓛 y) (superSymι 𝓛 z * superSymι 𝓛 w) =
      B x z * B y w + (-1 : k) ^ (p.val * r.val) * (B x w * B y z) := by
  have cx := isContraction_contractionOp hB hx
  have cy := isContraction_contractionOp hB hy
  have hy1 : superSymι 𝓛 y = superSymι 𝓛 y * 1 := (mul_one _).symm
  rw [hy1, pairing_ι_mul, pairing_ι_mul, pairing_one, cx.2 r z hz, contractionOp_ι hB hx hw,
    map_add, map_smul, map_smul, contractionOp_ι hB hy hw, mul_smul_comm, mul_one, map_smul,
    contractionOp_ι hB hy hz, map_add, map_smul, map_smul, map_smul, map_smul, map_one,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, map_smul, map_one, smul_eq_mul,
    mul_one]

end SuperSymmetricAlgebra

end KontsevichCarriers

end

noncomputable section

namespace KontsevichCarriers

namespace SuperSymmetricAlgebra

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  {𝓛 : ZMod 2 → Submodule ℂ L} [DirectSum.Decomposition 𝓛]

/-- The named implication: once the pairing of `superPairingStatement` is unique, in the even
case it is the module's `symmetricPairing b B` read through `e`. -/
theorem evenPairingStatement_of_superPairingStatement (b : Module.Basis ι ℂ L)
    (B : LinearMap.BilinForm ℂ L) (hS : superPairingStatement (𝓛 := 𝓛) B) :
    evenPairingStatement 𝓛 b B := fun h =>
  ⟨superSymEquivMvPolynomial h b, superSymEquivMvPolynomial_ι h b, fun P h1 h2 h3 u v => by
    obtain ⟨_, _, huniq⟩ := hS (even_form_of_odd_eq_bot h B)
    rw [(huniq P ⟨h1, h2, h3⟩).trans (huniq _ (pullbackPairing_spec h b B)).symm,
      pullbackPairing_apply]⟩

/-- The even pairing statement with the generator on the left, discharged by the existence and
uniqueness of the left pairing. -/
theorem evenPairingStatement_holds (b : Module.Basis ι ℂ L) (B : LinearMap.BilinForm ℂ L) :
    evenPairingStatement 𝓛 b B :=
  evenPairingStatement_of_superPairingStatement b B (superPairingStatement_holds B)

end SuperSymmetricAlgebra

end KontsevichCarriers

end

noncomputable section

namespace KontsevichCarriers

namespace SuperSymmetricAlgebra

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [DirectSum.Decomposition 𝓛]

/-- With no odd part, every vector is even. -/
theorem mem_zero_of_odd_eq_bot (h𝓛 : 𝓛 1 = ⊥) (x : L) : x ∈ 𝓛 0 := by
  induction x using DirectSum.Decomposition.inductionOn 𝓛 with
  | zero => exact zero_mem _
  | homogeneous x =>
    obtain ⟨x, hx⟩ := x
    rename_i i
    have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
    rcases h2 i with rfl | rfl
    · exact hx
    · rw [h𝓛, Submodule.mem_bot] at hx
      change x ∈ 𝓛 0
      rw [hx]
      exact zero_mem _
  | add x y hx hy => exact add_mem hx hy

/-- With no odd part, every generator commutes with everything. -/
theorem mul_ι_eq_ι_mul (h𝓛 : 𝓛 1 = ⊥) (x : L) (s : SuperSymmetricAlgebra 𝓛) :
    s * superSymι 𝓛 x = superSymι 𝓛 x * s := by
  have hx := mem_zero_of_odd_eq_bot h𝓛 x
  induction s using induction with
  | one => rw [one_mul, mul_one]
  | add s t hs ht => rw [add_mul, mul_add, hs, ht]
  | smul c s hs => rw [smul_mul_assoc, mul_smul_comm, hs]
  | ι_mul q y hy s hs =>
    have hy0 := mem_zero_of_odd_eq_bot h𝓛 y
    rw [mul_assoc, hs, ← mul_assoc, ← mul_assoc, ι_mul_ι 𝓛 hy0 hx]
    simp

/-- With no odd part, a pairing with the header's three clauses (generator on the left) has
the three clauses with the generator on the right. -/
theorem rightClauses_of_leftClauses (h𝓛 : 𝓛 1 = ⊥) (B : LinearMap.BilinForm k L)
    (P : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛 →ₗ[k] k)
    (hP : P 1 1 = 1 ∧ (∀ y t, P 1 (superSymι 𝓛 y * t) = 0) ∧
      ∀ (p : ZMod 2) (x : L), x ∈ 𝓛 p → ∀ D, IsContraction B p x D →
        ∀ s t, P (superSymι 𝓛 x * s) t = P s (D t)) :
    P 1 1 = 1 ∧ (∀ y t, P 1 (superSymι 𝓛 y * t) = 0) ∧
      ∀ (p : ZMod 2) (x : L), x ∈ 𝓛 p → ∀ D, IsContraction B p x D →
        ∀ s t, P (s * superSymι 𝓛 x) t = P s (D t) :=
  ⟨hP.1, hP.2.1, fun p x hx D hD s t => by
    rw [mul_ι_eq_ι_mul h𝓛]
    exact hP.2.2 p x hx D hD s t⟩

variable {B : LinearMap.BilinForm k L}

/-- With no odd part, the header's pairing is the right pairing. -/
theorem pairing_eq_pairingRight (h𝓛 : 𝓛 1 = ⊥) (hB : IsEvenForm 𝓛 B) :
    pairing B hB = pairingRight B hB := by
  have hL : pairing B hB 1 1 = 1 ∧ (∀ y t, pairing B hB 1 (superSymι 𝓛 y * t) = 0) ∧
      ∀ (p : ZMod 2) (x : L), x ∈ 𝓛 p → ∀ D, IsContraction B p x D →
        ∀ s t, pairing B hB (superSymι 𝓛 x * s) t = pairing B hB s (D t) := by
    refine ⟨by rw [pairing_one, map_one], fun y t => by rw [pairing_one, counit_ι_mul],
      fun p x hx D hD s t => ?_⟩
    rw [pairing_ι_mul, isContraction_unique (isContraction_contractionOp hB hx) hD]
  obtain ⟨h1, h2, h3⟩ := rightClauses_of_leftClauses h𝓛 B _ hL
  exact pairingRight_unique hB _ h1 h2 h3

/-- With no odd part, the header's metric statement holds: every pairing with the header's
three clauses vanishes on the coinvariant relations against the invariants. -/
theorem superPairingMetricStatement_of_odd_eq_bot (h𝓛 : 𝓛 1 = ⊥) (g : LieSuperalgebra 𝓛) :
    superPairingMetricStatement g B := by
  intro hB _ hBi P hP s hs t ht
  change IsEvenForm 𝓛 B at hB
  obtain ⟨h1, h2, h3⟩ := rightClauses_of_leftClauses h𝓛 B P hP
  rw [pairingRight_unique hB P h1 h2 h3]
  exact pairingRight_eq_zero g hB hBi hs ht

end SuperSymmetricAlgebra

end KontsevichCarriers

end

