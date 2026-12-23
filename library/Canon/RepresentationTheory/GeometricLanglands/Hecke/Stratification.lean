import Canon.RepresentationTheory.GeometricLanglands.Hecke.Functor
import Canon.RepresentationTheory.Algebraic.RepresentationRing
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.RingTheory.LaurentSeries

noncomputable section

universe u v

open CategoryTheory

namespace Matrix.GeneralLinearGroup

/-- `P_{n,m}^{++}`, the partitions of `m` into at most `n` parts, as dominant weights of `GL_n`:
`λ_1 ≥ ⋯ ≥ λ_n ≥ 0` with `Σ λ_i = m`, a subset of `P_n^+ = dominantWeights n`.
See more: fgkv-geometric-whittaker, §3.3, unnumbered (p. 11).
See more: fgv-whittaker-patterns, formula (A.5), unnumbered.
Catalogue: rt-not-dominant-weight-partition-correspondence-gl-n. -/
def partitionWeights (n m : ℕ) : Set (Fin n → ℤ) :=
  {μ | μ ∈ dominantWeights n ∧ (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = m}

variable {k : Type*} [Field k] {n : ℕ}

/-- The lattice `M = g·O^n ⊂ K^n` is in position `≤ λ` (`λ` dominant) relative to `M'' = O^n`: for
`V = Λ^i(std)`, `V_{M''}(⟨w₀λ, ω_i⟩x) ⊂ V_M ⊂ V_{M''}(⟨λ, ω_i⟩x)`. That is, every `i × i` minor of
`g` has order `≥ -(λ_1 + ⋯ + λ_i)` and every `i × i` minor of `g⁻¹` has order
`≥ λ_n + ⋯ + λ_{n-i+1}`, for `0 ≤ i ≤ n`.
See more: fgv-whittaker-patterns.
Catalogue: rt-def-hecke-stack-bounded-modification-type. -/
def IsBoundedModification (lam : Fin n → ℤ) (g : GL (Fin n) (LaurentSeries k)) : Prop :=
  ∀ (i : ℕ) (hi : i ≤ n) (r c : Fin i → Fin n),
    (((-∑ j : Fin i, lam (Fin.castLE hi j) : ℤ)) : WithTop ℤ) ≤
        ((g : Matrix (Fin n) (Fin n) (LaurentSeries k)).submatrix r c).det.orderTop ∧
      (((∑ j : Fin i, lam (Fin.rev (Fin.castLE hi j)) : ℤ)) : WithTop ℤ) ≤
        (((g⁻¹ : GL (Fin n) (LaurentSeries k)) : Matrix (Fin n) (Fin n) (LaurentSeries k)).submatrix
          r c).det.orderTop

/-- `ord_{Λ^i M}(v)`, `M = g·O^n`: the order at `x` of `v ∈ Λ^i K^n`, given by its Plücker
coordinates `v_t` in the basis `e_t` of `Λ^i O^n`, as a section of `Λ^i M`. It is the least order
of the coordinates `Σ_t det(g⁻¹)_{s,t} v_t` of `v` in the basis `Λ^i(g) e_s`; `⊤` for `v = 0`.
See more: gaitsgory-vanishing-conjecture, §7.12, unnumbered.
Catalogue: rt-con-stratification-hecke-stack-hqn-zero-pole-orders. -/
def latticeOrder (g : GL (Fin n) (LaurentSeries k)) (i : ℕ)
    (v : {s : Finset (Fin n) // s.card = i} → LaurentSeries k) : WithTop ℤ :=
  Finset.univ.inf fun s : {s : Finset (Fin n) // s.card = i} =>
    (∑ t : {s : Finset (Fin n) // s.card = i}, (((g⁻¹ : GL (Fin n) (LaurentSeries k)) :
    Matrix (Fin n) (Fin n) (LaurentSeries k)).submatrix ⇑(s.1.orderEmbOfFin s.2)
      ⇑(t.1.orderEmbOfFin t.2)).det * v t).orderTop

/-- `^{d1,d2}_x HQn` on the local model at `x`: the data `(g, κ)` with `M = g·O^n ⊂ M'' = O^n`
and `M''/M` of length `1` (`ord det g = 1`, as in `H = Mod^1_n`), and `κ_i ∈ Λ^i K^n`
(`i = 1, …, n`, in the coordinates of `M''`) such that `κ_i` has a zero of order `d1_i` as a
section of `Λ^i M` and `κ''_i` a zero of order `d2_i` as a section of `Λ^i M''`. The Plücker
relations on `κ` are not imposed.
See more: gaitsgory-vanishing-conjecture, §7.12, unnumbered.
Catalogue: rt-con-stratification-hecke-stack-hqn-zero-pole-orders. -/
def zeroPoleStratum (d1 d2 : Fin n → ℕ) : Set (GL (Fin n) (LaurentSeries k) ×
    ∀ i : Fin n, {s : Finset (Fin n) // s.card = (i : ℕ) + 1} → LaurentSeries k) :=
  {p | (∀ a b, 0 ≤ ((p.1 : Matrix (Fin n) (Fin n) (LaurentSeries k)) a b).orderTop) ∧
    (p.1 : Matrix (Fin n) (Fin n) (LaurentSeries k)).det.orderTop = 1 ∧
    ∀ i : Fin n, latticeOrder p.1 ((i : ℕ) + 1) (p.2 i) = ((d1 i : ℤ) : WithTop ℤ) ∧
      latticeOrder 1 ((i : ℕ) + 1) (p.2 i) = ((d2 i : ℤ) : WithTop ℤ)}

end Matrix.GeneralLinearGroup

namespace AlgebraicGeometry

open Matrix.GeneralLinearGroup

variable {k : Type*} [Field k] {n : ℕ}

/-- `xHn^λ ⊂ xHn`: the points `z` of a Hecke stack of modifications at `x` (fibres of
`h→ : xHn → Bun_n`, `z ↦ M''`, identified by `fiberGr` with `Gr_{GL_n} = GL_n(K)/GL_n(O)`) whose
lattice `M = g·O^n` is in position `≤ λ` relative to `M''` for every representative `g`.
See more: fgv-whittaker-patterns, §A.1, unnumbered.
Catalogue: rt-def-hecke-stack-bounded-modification-type. -/
def boundedHeckeStack {Hn Bun : Type*} (hRight : Hn → Bun)
    (fiberGr : ∀ b, {z // hRight z = b} ≃
      GL (Fin n) (LaurentSeries k) ⧸ (map (n := Fin n) (HahnSeries.ofPowerSeries ℤ k)).range)
    (lam : Fin n → ℤ) : Set Hn :=
  {z | ∀ g : GL (Fin n) (LaurentSeries k),
    fiberGr (hRight z) ⟨z, rfl⟩ = QuotientGroup.mk g → IsBoundedModification lam g}

namespace HeckeCorrespondence

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] {Bun Xo : Type u}

/-- The stratification of `Hecke` by `Hecke_χ`: the relative position of `z = (F₁, F₂, x, α)`,
the `G(O)`-orbit in `G(O)\G(K)/G(O)` of its point of `Gr_x^{F₂} ≅ Gr_G`. `Hecke_χ` is the fibre
over the double coset of `t^χ` (which is `stratum χ`).
See more: beilinson-drinfeld-hitchin, §5.2.3-5.2.4, unnumbered (prose between 5.2.3 and 5.2.4).
Catalogue: rt-con-stratification-hecke-substacks-hecke-p. -/
def relativePosition (Hc : HeckeCorrespondence k H Bun Xo) (z : Hc.hecke) :
    DoubleCoset.Quotient ((ArcGroup.toLoopGroup k H k).range : Set (LoopGroup k H k))
      (ArcGroup.toLoopGroup k H k).range :=
  Quotient.liftOn' (Hc.fiberGr (Hc.hRight z) ⟨z, rfl⟩) (DoubleCoset.mk _ _) fun a b hab =>
    (DoubleCoset.eq _ _ a b).mpr ⟨1, Subgroup.one_mem _, a⁻¹ * b,
      QuotientGroup.leftRel_apply.mp hab, by rw [one_mul, mul_inv_cancel_left]⟩

end HeckeCorrespondence

end AlgebraicGeometry

namespace CategoryTheory.Functor

variable {R O Z : Type*} [Ring R] [CommRing O] [CommRing Z] {Hecke : Type*} [Category Hecke]

/-- `Γ_Hecke : D^Hecke_{κ_c}-mod^reg → ĝ_{κ_c}-mod^reg`, `F ↦ Γ(Gr, F) ⊗_{Fun(Isom)} Z^reg`: the
fibre at the unit section `ε : Fun(Isom) → Z^reg` of `Γ(Gr, F)` with its action `act` of
`Fun(Isom)` by `ĝ`-endomorphisms, that is `Γ(Gr, F)/(ker ε)·Γ(Gr, F)` (`ε` being surjective).
See more: frenkel-langlands-loop-groups, formula (10.3-22).
See more: frenkel-gaitsgory-local-geometric-langlands, §8.5, unnumbered.
Catalogue: rt-con-functor-hecke. -/
def gammaHecke (Γ : Hecke ⥤ ModuleCat.{v} R) (act : ∀ F, O →+* Module.End R (Γ.obj F))
    (act_natural : ∀ {F F' : Hecke} (f : F ⟶ F') (a : O) (x : Γ.obj F),
      (Γ.map f).hom (act F a x) = act F' a ((Γ.map f).hom x))
    (ε : O →+* Z) : Hecke ⥤ ModuleCat.{v} R where
  obj F := ModuleCat.of R (Γ.obj F ⧸ Submodule.span R {y | ∃ a ∈ RingHom.ker ε, ∃ x, act F a x = y})
  map {F F'} f := ModuleCat.ofHom (Submodule.mapQ _ _ (Γ.map f).hom (Submodule.span_le.mpr (by
    rintro _ ⟨a, ha, x, rfl⟩
    exact Submodule.subset_span ⟨a, ha, (Γ.map f).hom x, (act_natural f a x).symm⟩)))
  map_id F := by
    ext x
    simp only [map_id, ModuleCat.hom_id, Submodule.mapQ_id, ModuleCat.ofHom_id, LinearMap.id_comp,
      Submodule.mkQ_apply]
  map_comp f g := by
    ext x
    simp only [map_comp, ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]

end CategoryTheory.Functor
