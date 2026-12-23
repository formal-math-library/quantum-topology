import Canon.RingTheory.FormalGroup.Cartier.Ring
import Mathlib.RingTheory.WittVector.Teichmuller

noncomputable section

open CategoryTheory MvPowerSeries Filter Topology

universe u v w

namespace ComplementaryLemmas

/-- The topology (27.1.4) of `Mor(I, J)` is Hausdorff: two elements that differ have different
coefficients at some monomial, and the coefficients at a monomial are locally constant. -/
theorem t2Space_mor {A I J : Type*} [CommRing A] : T2Space (InfiniteDimFormalGroup.Mor A I J) := by
  refine ⟨fun α β h ↦ ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : I →₀ ℕ, (fun j ↦ coeff n (α.toFun j)) ≠ fun j ↦ coeff n (β.toFun j) := by
    by_contra! H
    exact h (InfiniteDimFormalGroup.Mor.ext (funext fun j ↦
      MvPowerSeries.ext fun n ↦ congrFun (H n) j))
  have hopen (s : Set (J → A)) :
      IsOpen ((fun (γ : InfiniteDimFormalGroup.Mor A I J) j ↦ coeff n (γ.toFun j)) ⁻¹' s) :=
    (iInf_le (fun n : I →₀ ℕ ↦ TopologicalSpace.induced
      (fun (γ : InfiniteDimFormalGroup.Mor A I J) j ↦ coeff n (γ.toFun j)) ⊥) n) _ ⟨s, trivial, rfl⟩
  exact ⟨_, _, hopen {fun j ↦ coeff n (α.toFun j)}, hopen {fun j ↦ coeff n (β.toFun j)}, rfl, rfl,
    Disjoint.preimage _ (Set.disjoint_singleton.2 hn)⟩

end ComplementaryLemmas

namespace InfiniteDimFormalGroup.FGA.CartierRing

variable (A : Type u) [CommRing A] (M : Type w) [AddCommGroup M]
  [DistribMulAction (CartierRing.{u, v} A) M]

/-- The laws `(P + Q)x = Px + Qx`, `0x = 0` of a `Cart(A)`-module beyond `DistribMulAction`.
See more: Hazewinkel, Formal Groups and Applications, Definition (26.1.7).
Catalogue: ht-def-reduced-cartier-module. -/
class IsModule : Prop where
  /-- `(P + Q)x = Px + Qx`. -/
  add_smul (P Q : CartierRing.{u, v} A) (x : M) : (P + Q) • x = P • x + Q • x
  /-- `0x = 0`. -/
  zero_smul (x : M) : (0 : CartierRing.{u, v} A) • x = 0

variable [TopologicalSpace M] [IsTopologicalAddGroup M]

/-- `𝒞ⁿ`: the closure of the sum of the subgroups `V_i 𝒞`, `i ≥ n`, so `𝒞⁰ = 𝒞¹ ⊇ V_1 𝒞`.
See more: Hazewinkel, Formal Groups and Applications, Definition (26.1.7).
Catalogue: ht-def-reduced-cartier-module. -/
def vFiltration (n : ℕ) : AddSubgroup M :=
  (⨆ (i : ℕ+) (_ : n ≤ (i : ℕ)), (DistribSMul.toAddMonoidHom M
    (verschiebungOperator i : CartierRing.{u, v} A)).range).topologicalClosure

/-- A Hausdorff topological `Cart(A)`-module `𝒞` is reduced: (i) `Σ xᵢyᵢ` converges whenever
`xᵢ → 0` along the cofinite filter; (ii) the `𝒞ⁿ` form a basis of neighbourhoods of `0`; (iii) `V_m`
induces a bijection `𝒞/𝒞² ≅ 𝒞ᵐ/𝒞ᵐ⁺¹` (well defined and injective; surjective); (iv) `𝒞/𝒞²` is a free
`A`-module, `a` acting by `⟨a⟩`: the classes of some `e ⊆ 𝒞` form a basis.

Here `𝒞` is also required to be Hausdorff. The curves of a formal group law are,
by (26.1.1), and Theorem (26.1.8), that the reduced modules are exactly these, fails without that condition:
every module with the trivial topology satisfies (i) to (iv).
See more: Hazewinkel, Formal Groups and Applications, Definition (26.1.7).
Catalogue: ht-def-reduced-cartier-module. -/
structure IsReduced [ContinuousSMul (CartierRing.{u, v} A) M] : Prop extends IsModule A M where
  /-- `𝒞` is Hausdorff. For the curves of a formal group law this is filled in. -/
  t2Space : T2Space M := by first | infer_instance | exact ComplementaryLemmas.t2Space_mor
  /-- (i) `Σ xᵢyᵢ` converges when `xᵢ → 0` along the complements of finite sets. -/
  summable {ι : Type w} (x : ι → CartierRing.{u, v} A) (y : ι → M)
    (hx : Tendsto x cofinite (𝓝 0)) : Summable fun i ↦ x i • y i
  /-- (ii) the topology of `𝒞` is the one defined by the `𝒞ⁿ`. -/
  hasBasis : (𝓝 (0 : M)).HasBasis (fun _ ↦ True) fun n ↦ (vFiltration.{u, v} A M n : Set M)
  /-- (iii) `V_m x ∈ 𝒞ᵐ⁺¹ ↔ x ∈ 𝒞²`. -/
  verschiebung_smul_mem_iff (m : ℕ+) (x : M) :
    (verschiebungOperator m : CartierRing.{u, v} A) • x ∈ vFiltration.{u, v} A M (m + 1) ↔
      x ∈ vFiltration.{u, v} A M 2
  /-- (iii) `𝒞ᵐ = V_m 𝒞 + 𝒞ᵐ⁺¹`. -/
  exists_verschiebung_smul_sub_mem (m : ℕ+) (y : M) (hy : y ∈ vFiltration.{u, v} A M m) :
    ∃ x, (verschiebungOperator m : CartierRing.{u, v} A) • x - y ∈ vFiltration.{u, v} A M (m + 1)
  /-- (iv) `𝒞/𝒞²` is a free `A`-module through `⟨a⟩`. -/
  exists_basis : ∃ e : Set M, (∀ x : M, ∃ c : e →₀ A, x - c.sum (fun j a ↦
      (homothetyOperator a : CartierRing.{u, v} A) • (j : M)) ∈ vFiltration.{u, v} A M 2) ∧
    ∀ c : e →₀ A, c.sum (fun j a ↦ (homothetyOperator a : CartierRing.{u, v} A) • (j : M)) ∈
      vFiltration.{u, v} A M 2 → c = 0

end InfiniteDimFormalGroup.FGA.CartierRing

namespace InfiniteDimFormalGroup

variable {A : Type u} [CommRing A] {I : Type*}

/-- A curve `γ ∈ 𝒞(F; A)` is `p`-typical: `f_ℓ γ = 0` for every prime `ℓ ≠ p`, i.e. the `F`-sum
`γ(t) +_F γ(ζt) +_F ⋯ +_F γ(ζ^{ℓ-1}t) = (f_ℓ γ)(t^ℓ)` vanishes over `A[ζ] = A[x]/(Φ_ℓ(x))`.
See more: Hazewinkel, Formal Groups and Applications, (27.7.9).
Catalogue: ht-def-the-ring-cart-p-a. -/
def Curve.IsPTypical (p : ℕ) {F : InfiniteDimFormalGroup A I} (γ : F.Curve) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p →
    let B := AdjoinRoot (Polynomial.cyclotomic ℓ A)
    let g : ℕ → I → MvPowerSeries Unit B := fun k i ↦
      rescale (fun _ ↦ AdjoinRoot.root _ ^ k) (map (algebraMap A B) (Mor.toFun γ i))
    (List.range (ℓ - 1)).foldr (fun k σ ↦ subst₂ (fun i ↦ map (algebraMap A B) (F.law i))
      (g k) σ) (g (ℓ - 1)) = 0

variable (A) in
/-- `Cart_p(A)`, the ring of operators of `𝒞_p(-; A)`: maps `Q` of the `p`-typical curves of every
`F ∈ FGA` with `Q(α_* γ) = α_*(Q γ)` for every homomorphism `α : F → G` (whenever `α_* γ` is
`p`-typical, which is always the case, a result).
See more: Hazewinkel, Formal Groups and Applications, (27.7.9).
Catalogue: ht-def-the-ring-cart-p-a. -/
@[ext]
structure FGA.PTypicalCartierRing (p : ℕ) where
  /-- The component `Q : 𝒞_p(F; A) → 𝒞_p(F; A)`. -/
  app (F : FGA.{u, v} A) : {γ : F.law.Curve // γ.IsPTypical p} → {γ : F.law.Curve // γ.IsPTypical p}
  /-- `Q(α_* γ) = α_*(Q γ)`. -/
  naturality {F G : FGA.{u, v} A} (α : F ⟶ G) (γ : {γ : F.law.Curve // γ.IsPTypical p})
    (h : Curve.IsPTypical (F := G.law) p (Mor.comp (Hom.toMor (α : Hom F.law G.law)) γ.1)) :
    (app G ⟨_, h⟩).1 = Mor.comp (Hom.toMor (α : Hom F.law G.law)) (app F γ).1

/-- The product `PQ = P ∘ Q` and unit `1 = id` of `Cart_p(A)`.
See more: Hazewinkel, Formal Groups and Applications, (27.7.9).
Catalogue: ht-def-the-ring-cart-p-a. -/
instance (p : ℕ) : Monoid (FGA.PTypicalCartierRing.{u, v} A p) where
  mul P Q := ⟨fun F ↦ P.app F ∘ Q.app F, fun {F G} α γ h ↦ by
    have e : Q.app G ⟨_, h⟩ = ⟨_, Q.naturality α γ h ▸ (Q.app G ⟨_, h⟩).2⟩ :=
      Subtype.ext (Q.naturality α γ h)
    simp only [Function.comp_apply, e]
    exact P.naturality α _ _⟩
  one := ⟨fun _ ↦ id, fun _ _ _ ↦ rfl⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- The zero `0γ = 0` of `Cart_p(A)` (the zero curve is `p`-typical, `F(0, 0) = 0`).
See more: Hazewinkel, Formal Groups and Applications, (27.7.9).
Catalogue: ht-def-the-ring-cart-p-a. -/
instance (p : ℕ) : Zero (FGA.PTypicalCartierRing.{u, v} A p) where
  zero := ⟨fun F _ ↦ ⟨0, fun ℓ _ _ ↦ by
    dsimp only
    have hg (k : ℕ) : (fun i ↦ rescale (fun _ ↦ AdjoinRoot.root (Polynomial.cyclotomic ℓ A) ^ k)
        (map (algebraMap A (AdjoinRoot (Polynomial.cyclotomic ℓ A)))
          (Mor.toFun (0 : F.law.Curve) i))) = 0 :=
      funext fun _ ↦ by
        change rescale _ (map _ 0) = 0
        rw [map_zero, map_zero]
    have h0 : subst₂ (fun i ↦ map (algebraMap A (AdjoinRoot (Polynomial.cyclotomic ℓ A)))
        (F.law.law i)) (0 : F.ι → MvPowerSeries Unit (AdjoinRoot (Polynomial.cyclotomic ℓ A)))
          0 = 0 := by
      funext i
      have hp : (fun q : Fin 2 × F.ι ↦ ![(0 : F.ι → MvPowerSeries Unit
          (AdjoinRoot (Polynomial.cyclotomic ℓ A))), 0] q.1 q.2) = 0 := by
        funext q
        rcases q with ⟨k, j⟩
        fin_cases k <;> rfl
      simp only [subst₂]
      rw [hp]
      refine subst_zero_of_constantCoeff_zero ?_
      change constantCoeff (map _ (F.law.lawMor.toFun i)) = 0
      rw [constantCoeff_map, F.law.lawMor.constantCoeff_eq_zero, map_zero]
    simp only [hg]
    induction List.range (ℓ - 1) with
    | nil => rfl
    | cons k M ih => rw [List.foldr_cons, ih, h0]⟩,
    fun α _ _ ↦ Mor.ext (funext fun k ↦ (subst_zero_of_constantCoeff_zero
      ((Hom.toMor (α : Hom _ _)).constantCoeff_eq_zero k)).symm)⟩

/-- The sum `(P + Q)γ = Pγ +_F Qγ` of `Cart_p(A)`: `𝒞_p(F; A)` is closed under `+_F` (`F` is
commutative, so the `F`-sum of the `(γ +_F δ)(ζᵏt)` is that of the `γ(ζᵏt)` plus that of the
`δ(ζᵏt)`), and the sum is natural because `α(γ +_F δ) = α(γ) +_G α(δ)`.
See more: Hazewinkel, Formal Groups and Applications, (27.7.9).
Catalogue: ht-def-the-ring-cart-p-a. -/
instance (p : ℕ) : Add (FGA.PTypicalCartierRing.{u, v} A p) where
  add P Q :=
    have closure : ∀ {I : Type v} (F : InfiniteDimFormalGroup A I) [F.IsComm] (γ δ : F.Curve),
        γ.IsPTypical p → δ.IsPTypical p → Curve.IsPTypical p (γ + δ) := by
      intro I F hF γ δ hγ hδ ℓ hℓ hne
      have h1 := hγ ℓ hℓ hne
      have h2 := hδ ℓ hℓ hne
      dsimp only at h1 h2 ⊢
      set B := AdjoinRoot (Polynomial.cyclotomic ℓ A)
      set φ : A →+* B := algebraMap A B
      have fam2 {τ : Type v} {a b : I → MvPowerSeries τ B} (ha : HasSubst a) (hb : HasSubst b) :
          HasSubst (fun q : Fin 2 × I ↦ ![a, b] q.1 q.2) :=
        ⟨fun
          | (0, j) => ha.const_coeff j
          | (1, j) => hb.const_coeff j, fun d ↦
          (((ha.coeff_zero d).image (Prod.mk 0)).union ((hb.coeff_zero d).image (Prod.mk 1))).subset
            fun
              | (0, j), h => Or.inl ⟨j, h, rfl⟩
              | (1, j), h => Or.inr ⟨j, h, rfl⟩⟩
      have famU {a b : I → MvPowerSeries Unit B} (ha : HasSubst a) (hb : HasSubst b) :
          HasSubst (fun q : Fin 2 × I ↦ ![a, b] q.1 q.2) :=
        ⟨fun
          | (0, j) => ha.const_coeff j
          | (1, j) => hb.const_coeff j, fun d ↦
          (((ha.coeff_zero d).image (Prod.mk 0)).union ((hb.coeff_zero d).image (Prod.mk 1))).subset
            fun
              | (0, j), h => Or.inl ⟨j, h, rfl⟩
              | (1, j), h => Or.inr ⟨j, h, rfl⟩⟩
      have famA {a b : I → MvPowerSeries (Fin 2 × I) A} (ha : HasSubst a) (hb : HasSubst b) :
          HasSubst (fun q : Fin 2 × I ↦ ![a, b] q.1 q.2) :=
        ⟨fun
          | (0, j) => ha.const_coeff j
          | (1, j) => hb.const_coeff j, fun d ↦
          (((ha.coeff_zero d).image (Prod.mk 0)).union ((hb.coeff_zero d).image (Prod.mk 1))).subset
            fun
              | (0, j), h => Or.inl ⟨j, h, rfl⟩
              | (1, j), h => Or.inr ⟨j, h, rfl⟩⟩
      have famA3 {a b : I → MvPowerSeries (Fin 3 × I) A} (ha : HasSubst a) (hb : HasSubst b) :
          HasSubst (fun q : Fin 2 × I ↦ ![a, b] q.1 q.2) :=
        ⟨fun
          | (0, j) => ha.const_coeff j
          | (1, j) => hb.const_coeff j, fun d ↦
          (((ha.coeff_zero d).image (Prod.mk 0)).union ((hb.coeff_zero d).image (Prod.mk 1))).subset
            fun
              | (0, j), h => Or.inl ⟨j, h, rfl⟩
              | (1, j), h => Or.inr ⟨j, h, rfl⟩⟩
      have fam3 {a b c : I → MvPowerSeries Unit B} (ha : HasSubst a) (hb : HasSubst b)
          (hc : HasSubst c) : HasSubst (fun q : Fin 3 × I ↦ ![a, b, c] q.1 q.2) :=
        ⟨fun
          | (0, j) => ha.const_coeff j
          | (1, j) => hb.const_coeff j
          | (2, j) => hc.const_coeff j, fun d ↦
          ((((ha.coeff_zero d).image (Prod.mk 0)).union ((hb.coeff_zero d).image (Prod.mk 1))).union
            ((hc.coeff_zero d).image (Prod.mk 2))).subset fun
              | (0, j), h => Or.inl (Or.inl ⟨j, h, rfl⟩)
              | (1, j), h => Or.inl (Or.inr ⟨j, h, rfl⟩)
              | (2, j), h => Or.inr ⟨j, h, rfl⟩⟩
      have hX {τ : Type v} {S : Type u} [CommRing S] (f : I → τ) (hf : Function.Injective f) :
          HasSubst (fun i ↦ (X (f i) : MvPowerSeries τ S)) :=
        ⟨fun _ ↦ by simp only [constantCoeff_X, IsNilpotent.zero],
          fun d ↦ ((HasSubst.X (S := S) (σ := τ)).coeff_zero d).preimage hf.injOn⟩
      set L : I → MvPowerSeries (Fin 2 × I) B := fun i ↦ map φ (F.law i)
      have hL : HasSubst L := F.hasSubst_law.map φ
      have hsub {τ : Type v} {a b : I → MvPowerSeries τ B} (ha : HasSubst a) (hb : HasSubst b) :
          HasSubst (subst₂ L a b) := by
        have h := hL.comp (fam2 ha hb)
        simp only [coe_substAlgHom] at h
        exact h
      have hsubU {a b : I → MvPowerSeries Unit B} (ha : HasSubst a) (hb : HasSubst b) :
          HasSubst (subst₂ L a b) := by
        have h := hL.comp (famU ha hb)
        simp only [coe_substAlgHom] at h
        exact h
      have sub₂ {τ : Type v} {a b : I → MvPowerSeries τ B} (ha : HasSubst a) (hb : HasSubst b)
          {e : τ → MvPowerSeries Unit B} (he : HasSubst e) :
          (fun i ↦ (subst₂ L a b i).subst e) =
            subst₂ L (fun i ↦ (a i).subst e) (fun i ↦ (b i).subst e) := by
        funext i
        simp only [subst₂]
        rw [subst_comp_subst_apply (fam2 ha hb) he]
        congr 1
        funext q
        rcases q with ⟨k, j⟩
        fin_cases k <;> rfl
      have assocB : subst₂ L (subst₂ L (fun i ↦ (X (0, i) : MvPowerSeries (Fin 3 × I) B))
          fun i ↦ X (1, i)) (fun i ↦ X (2, i)) =
          subst₂ L (fun i ↦ (X (0, i) : MvPowerSeries (Fin 3 × I) B))
            (subst₂ L (fun i ↦ X (1, i)) fun i ↦ X (2, i)) := by
        have h := congrArg (fun s i ↦ MvPowerSeries.map φ (s i)) F.assoc
        have mp {a b : I → MvPowerSeries (Fin 3 × I) A} (ha : HasSubst a) (hb : HasSubst b)
            (i : I) : map φ (subst₂ F.law a b i) =
              subst₂ L (fun j ↦ map φ (a j)) (fun j ↦ map φ (b j)) i := by
          simp only [subst₂]
          rw [map_subst (famA3 ha hb)]
          congr 1
          funext q
          rcases q with ⟨k, j⟩
          fin_cases k <;> rfl
        have x3 (c : Fin 3) : HasSubst (fun i ↦ (X (c, i) : MvPowerSeries (Fin 3 × I) A)) :=
          hX (Prod.mk c) (Prod.mk_right_injective c)
        have s3 {a b : I → MvPowerSeries (Fin 3 × I) A} (ha : HasSubst a) (hb : HasSubst b) :
            HasSubst (subst₂ F.law a b) := by
          have h := F.hasSubst_law.comp (famA3 ha hb)
          simp only [coe_substAlgHom] at h
          exact h
        simp only [mp (s3 (x3 0) (x3 1)) (x3 2), mp (x3 0) (s3 (x3 1) (x3 2)), mp (x3 0) (x3 1),
          mp (x3 1) (x3 2), map_X] at h
        exact h
      have commB : subst₂ L (fun i ↦ (X (1, i) : MvPowerSeries (Fin 2 × I) B)) (fun i ↦ X (0, i)) =
          L := by
        have h := congrArg (fun s i ↦ MvPowerSeries.map φ (s i)) hF.comm
        have x2 (c : Fin 2) : HasSubst (fun i ↦ (X (c, i) : MvPowerSeries (Fin 2 × I) A)) :=
          hX (Prod.mk c) (Prod.mk_right_injective c)
        refine Eq.trans ?_ h
        funext i
        simp only [subst₂]
        rw [map_subst (famA (x2 1) (x2 0))]
        congr 1
        funext q
        rcases q with ⟨k, j⟩
        fin_cases k <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, map_X]
      have add_assoc' {a b c : I → MvPowerSeries Unit B} (ha : HasSubst a) (hb : HasSubst b)
          (hc : HasSubst c) : subst₂ L (subst₂ L a b) c = subst₂ L a (subst₂ L b c) := by
        have e := fam3 ha hb hc
        have x3 (k : Fin 3) : HasSubst (fun i ↦ (X (k, i) : MvPowerSeries (Fin 3 × I) B)) :=
          hX (Prod.mk k) (Prod.mk_right_injective k)
        have h := congrArg (fun s i ↦ (s i).subst (fun q : Fin 3 × I ↦ ![a, b, c] q.1 q.2)) assocB
        rw [sub₂ (hsub (x3 0) (x3 1)) (x3 2) e, sub₂ (x3 0) (hsub (x3 1) (x3 2)) e,
          sub₂ (x3 0) (x3 1) e, sub₂ (x3 1) (x3 2) e] at h
        simp only [subst_X e] at h
        exact h
      have add_comm' {a b : I → MvPowerSeries Unit B} (ha : HasSubst a) (hb : HasSubst b) :
          subst₂ L a b = subst₂ L b a := by
        have e := famU ha hb
        have x2 (k : Fin 2) : HasSubst (fun i ↦ (X (k, i) : MvPowerSeries (Fin 2 × I) B)) :=
          hX (Prod.mk k) (Prod.mk_right_injective k)
        have h := congrArg (fun s i ↦ (s i).subst (fun q : Fin 2 × I ↦ ![a, b] q.1 q.2)) commB
        rw [sub₂ (x2 1) (x2 0) e] at h
        simp only [subst_X e] at h
        exact h.symm
      have add_zero' : subst₂ L (0 : I → MvPowerSeries Unit B) 0 = 0 := by
        funext i
        have hp : (fun q : Fin 2 × I ↦ ![(0 : I → MvPowerSeries Unit B), 0] q.1 q.2) = 0 := by
          funext q
          rcases q with ⟨k, j⟩
          fin_cases k <;> rfl
        simp only [subst₂]
        rw [hp]
        refine subst_zero_of_constantCoeff_zero ?_
        change constantCoeff (map φ (F.lawMor.toFun i)) = 0
        rw [constantCoeff_map, F.lawMor.constantCoeff_eq_zero, map_zero]
      have hfold (a : ℕ → I → MvPowerSeries Unit B) (ha : ∀ k, HasSubst (a k)) (m : ℕ) :
          ∀ M : List ℕ, HasSubst (M.foldr (fun k σ ↦ subst₂ L (a k) σ) (a m)) := by
        intro M
        induction M with
        | nil => exact ha m
        | cons k M ih => exact hsubU (ha k) ih
      have fold (a b : ℕ → I → MvPowerSeries Unit B) (ha : ∀ k, HasSubst (a k))
          (hb : ∀ k, HasSubst (b k)) (m : ℕ) : ∀ M : List ℕ,
          M.foldr (fun k σ ↦ subst₂ L (subst₂ L (a k) (b k)) σ) (subst₂ L (a m) (b m)) =
            subst₂ L (M.foldr (fun k σ ↦ subst₂ L (a k) σ) (a m))
              (M.foldr (fun k σ ↦ subst₂ L (b k) σ) (b m)) := by
        intro M
        induction M with
        | nil => rfl
        | cons k M ih =>
          simp only [List.foldr_cons]
          rw [ih]
          have hA := hfold a ha m M
          have hB := hfold b hb m M
          rw [add_assoc' (ha k) (hb k) (hsubU hA hB), ← add_assoc' (hb k) hA hB,
            add_comm' (hb k) hA, add_assoc' hA (hb k) hB, ← add_assoc' (ha k) hA (hsubU (hb k) hB)]
      have G (k : ℕ) : (fun i ↦ rescale (fun _ ↦ AdjoinRoot.root (Polynomial.cyclotomic ℓ A) ^ k)
          (map φ (Mor.toFun (γ + δ) i))) =
          subst₂ L (fun i ↦ rescale (fun _ ↦ AdjoinRoot.root (Polynomial.cyclotomic ℓ A) ^ k)
            (map φ (Mor.toFun γ i)))
            (fun i ↦ rescale (fun _ ↦ AdjoinRoot.root (Polynomial.cyclotomic ℓ A) ^ k)
              (map φ (Mor.toFun δ i))) := by
        have hm : (fun i ↦ map φ (Mor.toFun (γ + δ) i)) =
            subst₂ L (fun i ↦ map φ (Mor.toFun γ i)) (fun i ↦ map φ (Mor.toFun δ i)) := by
          funext i
          change map φ ((F.law i).subst (γ.pair δ).toFun) = _
          rw [map_subst (γ.pair δ).hasSubst]
          simp only [subst₂]
          congr 1
          funext q
          rcases q with ⟨k, j⟩
          fin_cases k <;> rfl
        have hγ' := γ.hasSubst.map φ
        have hδ' := δ.hasSubst.map φ
        have e := HasSubst.smul_X (R := B) (fun _ : Unit ↦
          AdjoinRoot.root (Polynomial.cyclotomic ℓ A) ^ k)
        have hr := congrArg (fun (s : I → MvPowerSeries Unit B) (i : I) ↦
          ((s i).subst ((fun _ : Unit ↦ AdjoinRoot.root (Polynomial.cyclotomic ℓ A) ^ k) • X) :
            MvPowerSeries Unit B)) hm
        simp only [rescale_eq_subst]
        refine hr.trans ?_
        funext i
        simp only [subst₂]
        rw [subst_comp_subst_apply (famU hγ' hδ') e]
        congr 1
        funext q
        rcases q with ⟨k, j⟩
        fin_cases k <;> rfl
      have hg (c : Curve F) (k : ℕ) : HasSubst (fun i ↦ rescale
          (fun _ ↦ AdjoinRoot.root (Polynomial.cyclotomic ℓ A) ^ k) (map φ (Mor.toFun c i))) := by
        have h := (c.hasSubst.map φ).comp (HasSubst.smul_X (R := B) (fun _ : Unit ↦
          AdjoinRoot.root (Polynomial.cyclotomic ℓ A) ^ k))
        simp only [coe_substAlgHom, ← rescale_eq_subst] at h
        exact h
      simp only [G]
      rw [fold _ _ (hg γ) (hg δ), h1, h2, add_zero']
    ⟨fun F γ ↦ ⟨(P.app F γ).1 + (Q.app F γ).1,
      @closure _ F.law F.isComm _ _ (P.app F γ).2 (Q.app F γ).2⟩, fun {F G} α γ h ↦ by
      let a : Mor A F.ι G.ι := Hom.toMor (α : Hom F.law G.law)
      have assoc {I₂ I₃ I₄ : Type v} (c : Mor A I₃ I₄) (b : Mor A I₂ I₃) (d : Mor A Unit I₂) :
          (c.comp b).comp d = c.comp (b.comp d) :=
        Mor.ext (funext fun _ ↦ subst_comp_subst_apply b.hasSubst d.hasSubst _)
      have pc {I₂ I₃ : Type v} (b c : Mor A I₂ I₃) (d : Mor A Unit I₂) :
          (b.pair c).comp d = (b.comp d).pair (c.comp d) :=
        Mor.ext (funext fun | (0, _) => rfl | (1, _) => rfl)
      have key (x y : Mor A Unit F.ι) :
          a.comp (Mor.add F.law x y) = Mor.add G.law (a.comp x) (a.comp y) := by
        have v0 : (Mor.var 0 : Mor A (Fin 2 × F.ι) F.ι).comp (x.pair y) = x :=
          Mor.ext (funext fun j ↦ subst_X (x.pair y).hasSubst (0, j))
        have v1 : (Mor.var 1 : Mor A (Fin 2 × F.ι) F.ι).comp (x.pair y) = y :=
          Mor.ext (funext fun j ↦ subst_X (x.pair y).hasSubst (1, j))
        change a.comp (F.law.lawMor.comp (x.pair y)) = G.law.lawMor.comp _
        rw [← assoc, (α : Hom F.law G.law).map_add, assoc, pc, assoc a (Mor.var 0), v0,
          assoc a (Mor.var 1), v1]
      change Mor.add G.law (P.app G ⟨_, h⟩).1 (Q.app G ⟨_, h⟩).1 =
        a.comp (Mor.add F.law (P.app F γ).1 (Q.app F γ).1)
      rw [P.naturality α γ h, Q.naturality α γ h]
      exact (key _ _).symm⟩

end InfiniteDimFormalGroup

/-- A reduced `Cart_p(A)`-module (Lazard): an abelian group `M` with additive operators `V = V_p`,
`f = f_p` and `⟨a⟩` subject to the rules of `Cart_p(A)` (`⟨a⟩⟨b⟩ = ⟨ab⟩`, `fV = p`,
`⟨a⟩V = V⟨aᵖ⟩`, `f⟨a⟩ = ⟨aᵖ⟩f`, `⟨a⟩ + ⟨b⟩ = Σ Vⁿ⟨sₙ⟩fⁿ` with `s` the Witt vector `[a] + [b]`),
with `M = lim M/VⁿM` (`V`-adically separated, complete), `V` injective, `M/VM` free through `⟨a⟩`.
See more: Hazewinkel, Formal Groups and Applications, Definition (27.7.20).
Catalogue: ht-def-reduced-cart-p-a-module-lazard. -/
structure ReducedPTypicalCartierModule (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A]
    (M : Type w) [AddCommGroup M] where
  /-- The Verschiebung `V_p`. -/
  verschiebung : AddMonoid.End M
  /-- The Frobenius `f_p`. -/
  frobenius : AddMonoid.End M
  /-- The homotheties `⟨a⟩`, multiplicative in `a`, `⟨1⟩ = 1`, `⟨0⟩ = 0`. -/
  homothety : A →*₀ AddMonoid.End M
  /-- `f_p V_p = p`. -/
  frobenius_verschiebung : frobenius * verschiebung = (p : AddMonoid.End M)
  /-- `⟨a⟩V_p = V_p⟨aᵖ⟩`. -/
  homothety_verschiebung (a : A) : homothety a * verschiebung = verschiebung * homothety (a ^ p)
  /-- `f_p⟨a⟩ = ⟨aᵖ⟩f_p`. -/
  frobenius_homothety (a : A) : frobenius * homothety a = homothety (a ^ p) * frobenius
  /-- `⟨a⟩ + ⟨b⟩ = Σₙ V_pⁿ⟨sₙ⟩f_pⁿ`, `s = [a] + [b] ∈ W_p(A)`, modulo `V_p^N M` for every `N`. -/
  homothety_add (a b : A) (x : M) (N : ℕ) : ∃ y, (verschiebung ^ N) y =
    homothety a x + homothety b x - ∑ n ∈ Finset.range N, (verschiebung ^ n)
      (homothety ((WittVector.teichmuller p a + WittVector.teichmuller p b).coeff n)
        ((frobenius ^ n) x))
  /-- `V_p` is injective. -/
  verschiebung_injective : Function.Injective verschiebung
  /-- Separated: `⋂ₙ V_pⁿ M = 0`. -/
  separated (x : M) (hx : ∀ n, ∃ y, (verschiebung ^ n) y = x) : x = 0
  /-- Complete: if `s_{n+1} - s_n ∈ V_pⁿ M` then some `x` has `x - s_n ∈ V_pⁿ M` for all `n`. -/
  complete (s : ℕ → M) (hs : ∀ n, ∃ y, (verschiebung ^ n) y = s (n + 1) - s n) :
    ∃ x, ∀ n, ∃ y, (verschiebung ^ n) y = x - s n
  /-- `M/V_p M` is a free `A`-module through `⟨a⟩`: the classes of some `e ⊆ M` form a basis. -/
  exists_basis : ∃ e : Set M,
    (∀ x, ∃ (c : e →₀ A) (y : M), verschiebung y = x - c.sum fun j a ↦ homothety a (j : M)) ∧
    ∀ c : e →₀ A, (∃ y, verschiebung y = c.sum fun j a ↦ homothety a (j : M)) → c = 0

/-- A reduced `Cart_p(A)`-module has finite `V`-dimension: it has a finite `V`-basis `e₁, …, e_h`,
every `x` being uniquely a `V`-adically convergent sum `Σ_{n ≥ 0, i} Vⁿ⟨a_{n,i}⟩eᵢ`.
See more: Hazewinkel, Formal Groups and Applications, Definition (27.7.20).
Catalogue: ht-def-reduced-cart-p-a-module-lazard. -/
def ReducedPTypicalCartierModule.HasFiniteVDimension {p : ℕ} [Fact p.Prime] {A : Type u}
    [CommRing A] {M : Type w} [AddCommGroup M] (R : ReducedPTypicalCartierModule p A M) : Prop :=
  ∃ (h : ℕ) (e : Fin h → M), ∀ x : M, ∃! a : ℕ → Fin h → A, ∀ N, ∃ y, (R.verschiebung ^ N) y =
    x - ∑ n ∈ Finset.range N, ∑ i, (R.verschiebung ^ n) (R.homothety (a n i) (e i))

namespace MvFormalGroup

variable {k : Type u} [Field k] {m n : ℕ}

/-- `α : F → G` has finite kernel: `k[[X₁, …, X_m]]/(α₁(X), …, α_n(X))`, the ring of the kernel,
is a finite-dimensional `k`-vector space.
See more: Hazewinkel, Formal Groups and Applications, (28.3.4) Isogenies.
Catalogue: ht-def-isogeny-of-formal-group-laws. -/
def Hom.HasFiniteKernel {F : MvFormalGroup k m} {G : MvFormalGroup k n} (α : Hom F G) : Prop :=
  Module.Finite k (MvPowerSeries (Fin m) k ⧸ Ideal.span (Set.range α.toFun))

/-- `α : F → G` is an isogeny: `dim F = dim G = m` and `α` has rank `m`, i.e. finite kernel.
See more: Hazewinkel, Formal Groups and Applications, (28.3.4) Isogenies.
Catalogue: ht-def-isogeny-of-formal-group-laws. -/
def Hom.IsIsogeny {F : MvFormalGroup k m} {G : MvFormalGroup k n} (α : Hom F G) : Prop :=
  m = n ∧ α.HasFiniteKernel

/-- `F` and `G` are isogenous: a chain `F = H₀, …, H_r = G` with an isogeny `Hᵢ → Hᵢ₊₁` or
`Hᵢ₊₁ → Hᵢ` for each `i`.
See more: Hazewinkel, Formal Groups and Applications, (28.3.7) The equivalence relation 'isogenous'.
Catalogue: ht-def-isogenous-formal-group-laws. -/
def IsIsogenous (F G : MvFormalGroup k m) : Prop :=
  Relation.ReflTransGen (fun F G : MvFormalGroup k m ↦
    (∃ α : Hom F G, α.IsIsogeny) ∨ ∃ β : Hom G F, β.IsIsogeny) F G

end MvFormalGroup

/-- Formal `A`-modules of dimension `m` over a field `l` are isogenous: the weakest equivalence
relation identifying `M`, `N` when there is a homomorphism of formal `A`-modules `α : M → N`
(`α([a]_M(X)) = [a]_N(α(X))`) with finite kernel.
See more: Hazewinkel, Formal Groups and Applications, (26.4.3) Classification up to isogeny,
definition of isogeny.
Catalogue: ht-def-isogeny-of-formal-groups-2. -/
def MvFormalAModule.IsIsogenous {A : Type u} [CommRing A] {l : Type v} [Field l] [Algebra A l]
    {m : ℕ} (M N : MvFormalAModule A l m) : Prop :=
  Relation.EqvGen (fun M N : MvFormalAModule A l m ↦ ∃ α : MvFormalGroup.Hom M.law N.law,
    (∀ a i, (α.toFun i).subst (M.smul a) = (N.smul a i).subst α.toFun) ∧ α.HasFiniteKernel) M N
