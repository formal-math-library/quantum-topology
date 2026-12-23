import Canon.RingTheory.FormalGroup.Cartier.Curves

noncomputable section

open CategoryTheory MvPowerSeries

universe u v

namespace InfiniteDimFormalGroup.FGA

variable (A : Type u) [CommRing A]

/-- An operator on the functor of curves `𝒞(-; A)`: a functor endomorphism `Q` of the set-valued
functor `𝒞(-; A) : FGA → Set`, i.e. maps `Q : 𝒞(F; A) → 𝒞(F; A)` for every formal group law `F`
such that `α_* ∘ Q = Q ∘ α_*` for every homomorphism `α : F → G`.
See more: Hazewinkel, Formal Groups and Applications, (27.2.3)-(27.2.4).
Catalogue: ht-def-operator-on-the-functor-of-curves. -/
abbrev CurveOperator : Type _ := End (curveFunctor.{u, v} (A := A))

variable {A}

variable (A) in
/-- The Cartier ring `Cart(A)`: the operators on `𝒞(-; A)`, with product the composite
`(PQ)γ = P(Qγ)`, unit the identity, sum `(P + Q)γ = Pγ +_F Qγ` and zero `γ ↦ 0`.
See more: Hazewinkel, Formal Groups and Applications, (27.2.11).
Catalogue: ht-con-cartier-ring. -/
abbrev CartierRing : Type _ := curveFunctor.{u, v} (A := A) ⟶ curveFunctor.{u, v} (A := A)

namespace CartierRing

/-- The product `PQ = P ∘ Q` and unit `1 = id` of `Cart(A)`, those of `End`.
See more: Hazewinkel, Formal Groups and Applications, (27.2.11).
Catalogue: ht-con-cartier-ring. -/
instance : Monoid (CartierRing.{u, v} A) := inferInstanceAs (Monoid (End _))

/-- The sum `(P + Q)γ = Pγ +_F Qγ` of operators, natural because every homomorphism `α : F → G`
satisfies `α(γ +_F δ) = α(γ) +_G α(δ)`.
See more: Hazewinkel, Formal Groups and Applications, (27.2.11).
Catalogue: ht-con-cartier-ring. -/
instance : Add (CartierRing.{u, v} A) where
  add P Q :=
    { app F := TypeCat.ofHom fun γ ↦ Mor.add F.law (NatTrans.app P F γ) (NatTrans.app Q F γ)
      naturality F G α := by
        ext γ : 3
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
        have hP := ConcreteCategory.congr_hom (P.naturality α) γ
        have hQ := ConcreteCategory.congr_hom (Q.naturality α) γ
        change Mor.add G.law (NatTrans.app P G (a.comp γ)) (NatTrans.app Q G (a.comp γ)) =
          a.comp (Mor.add F.law (NatTrans.app P F γ) (NatTrans.app Q F γ))
        change NatTrans.app P G (a.comp γ) = a.comp (NatTrans.app P F γ) at hP
        change NatTrans.app Q G (a.comp γ) = a.comp (NatTrans.app Q F γ) at hQ
        exact (congrArg₂ (Mor.add G.law) hP hQ).trans (key _ _).symm }

/-- The zero operator `γ ↦ 0` of `Cart(A)`.
See more: Hazewinkel, Formal Groups and Applications, (27.2.11).
Catalogue: ht-con-cartier-ring. -/
instance : Zero (CartierRing.{u, v} A) where
  zero :=
    { app F := TypeCat.ofHom fun _ ↦ (0 : F.law.Curve)
      naturality F G α := by
        ext γ : 3
        exact Mor.ext (funext fun k ↦ (subst_zero_of_constantCoeff_zero
          ((Hom.toMor (α : Hom F.law G.law)).constantCoeff_eq_zero k)).symm) }

/-- The right ideal `𝔲_n ⊆ Cart(A)`: the operators `Q` with `Q(γ) ∈ 𝒞ⁿ(F; A)` (`Q(γ) ≡ 0` modulo
degree `n`) for every `F` and every curve `γ`; the source's `Σ V_m⟨a_{m,i}⟩f_i` with
`a_{m,i} = 0` for `m < n`, so `𝔲_1 = Cart(A)`.
See more: Hazewinkel, Formal Groups and Applications, (27.2.13).
Catalogue: ht-con-cart-a-as-a-complete-topological-ring. -/
def filtration (n : ℕ) : Set (CartierRing.{u, v} A) :=
  {Q | ∀ (F : FGA.{u, v} A) (γ : F.law.Curve), NatTrans.app Q F γ ∈ Curve.filtration F.law n}

/-- The topology of `Cart(A)`: the coarsest topology making every evaluation `Q ↦ Q(γ)`,
`γ ∈ 𝒞(F; A)`, continuous for the topology (27.1.4) of `𝒞(F; A)`; the `𝔲_n` form a basis of
neighbourhoods of `0`.
See more: Hazewinkel, Formal Groups and Applications, (27.2.13).
Catalogue: ht-con-cart-a-as-a-complete-topological-ring. -/
instance : TopologicalSpace (CartierRing.{u, v} A) :=
  ⨅ (F : FGA.{u, v} A) (γ : F.law.Curve),
    @TopologicalSpace.induced _ F.law.Curve (fun Q ↦ NatTrans.app Q F γ) inferInstance

end CartierRing

/-- The composition operator `comp(χ)` of a series `χ(t) ∈ Mor(1, 1)` (no constant term): the
operator on `𝒞(F; A)` sending a curve `γ(t)` to its composite `γ(χ(t))` with `χ`, defined for
every formal group law `F` at once and natural in `F`.
See more: Hazewinkel, Formal Groups and Applications, (27.2.1)-(27.2.2).
Catalogue: ht-def-composition-operator. -/
def compOperator (χ : Mor A Unit Unit) : CartierRing.{u, v} A where
  app F := TypeCat.ofHom fun γ ↦ Mor.comp γ χ
  naturality F G α := by
    ext γ : 3
    exact Mor.ext (funext fun k ↦ subst_comp_subst_apply (Mor.hasSubst γ) χ.hasSubst _)

/-- The homothety operator `⟨a⟩ = comp(at)`, `⟨a⟩γ(t) = γ(at)`, a composition operator.
See more: Hazewinkel, Formal Groups and Applications, (27.2.1)-(27.2.2).
Catalogue: ht-def-composition-operator. -/
def homothetyOperator (a : A) : CartierRing.{u, v} A :=
  compOperator ⟨fun _ ↦ C a * X (), fun _ ↦ by simp only [map_mul, constantCoeff_X, mul_zero],
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp only [map_mul, constantCoeff_X, mul_zero]⟩

/-- The Verschiebung operator `V_n = comp(tⁿ)`, `V_nγ(t) = γ(tⁿ)`, a composition operator.
See more: Hazewinkel, Formal Groups and Applications, (27.2.1)-(27.2.2).
Catalogue: ht-def-composition-operator. -/
def verschiebungOperator (n : ℕ+) : CartierRing.{u, v} A :=
  compOperator ⟨fun _ ↦ X () ^ (n : ℕ),
    fun _ ↦ by simp only [map_pow, constantCoeff_X, zero_pow n.ne_zero],
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp only [map_pow, constantCoeff_X,
      zero_pow n.ne_zero]⟩

end InfiniteDimFormalGroup.FGA
