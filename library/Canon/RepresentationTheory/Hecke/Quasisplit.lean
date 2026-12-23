import Canon.RepresentationTheory.Hecke.Constructible

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- An automorphism `ι` of `W` is a diagram automorphism of `(W, S)` if `ι(S) = S` and `ιⁿ = 1`
for some `n ≥ 1`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §16.2, unnumbered, p. 66.
Catalogue: rt-con-quasisplit-case-hecke-algebra-unequal-parameters. -/
def IsDiagramAutomorphism (ι : MulAut W) : Prop :=
  ι '' Set.range cs.simple = Set.range cs.simple ∧ ∃ n : ℕ, 0 < n ∧ ι ^ n = 1

/-- The weight function `L : W → ℕ` of the quasisplit case: the restriction of the length `l̃` of
`(W̃, S̃)` to the fixed subgroup `W = W̃^ι`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §16.2, unnumbered, p. 66.
Catalogue: rt-con-quasisplit-case-hecke-algebra-unequal-parameters. -/
def quasisplitWeight (ι : MulAut W) (w : fixedSubgroup ι) : ℕ :=
  cs.length w

/-- The relative Weyl group `𝐖` of `J ⊆ S`: the elements `w ∈ W` with `w W_J = W_J w` (`w`
normalises `W_J`) and of minimal length in `w W_J`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.3, p. 4.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.6, p. 7.
Catalogue: rt-con-relative-weyl-group-2, rt-con-relative-weyl-group. -/
def relativeWeylGroup (J : Set B) : Set W :=
  {w | w ∈ Subgroup.normalizer (cs.parabolicSubgroup J : Set W) ∧
    ∀ x ∈ cs.parabolicSubgroup J, cs.length w ≤ cs.length (w * x)}

/-- The fixed points `W^u = {w ∈ 𝐖 | u(w) = w}` of an automorphism `u` on the relative Weyl group.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.3, p. 4.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.6, p. 7.
Catalogue: rt-con-relative-weyl-group-2, rt-con-relative-weyl-group. -/
def relativeFixedWeylGroup (u : MulAut W) (J : Set B) : Set W :=
  cs.relativeWeylGroup J ∩ fixedSubgroup u

/-- The set `u\(S−J)` of `u`-orbits on `S − J` (indexing the simple reflections of `W^u`): the sets
`{j | uⁿ(s_i) = s_j for some n ∈ ℤ}` for `i ∉ J`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.3, p. 4.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.6, p. 7.
Catalogue: rt-con-relative-weyl-group-2, rt-con-relative-weyl-group. -/
def relativeSimpleOrbits (u : MulAut W) (J : Set B) : Set (Set B) :=
  {k | ∃ i ∉ J, k = {j | ∃ n : ℤ, (u ^ n) (cs.simple i) = cs.simple j}}

/-- `J ⊆ S` is `u`-excellent, for an automorphism `u` of `W` with `u(S) = S`: `J` is `u`-stable,
`W_J` is finite, and for every `u`-orbit `k` on `S − J` with `W_{J∪k}` finite (`k ∈ K`) the longest
element `w₀^{J∪k}` conjugates `J` to itself, `w₀^{J∪k} J (w₀^{J∪k})⁻¹ = J`. The source takes `W` to
be a Weyl group or an affine Weyl group; here `(W, S)` is any Coxeter system.
See more: Lusztig, *Hecke algebras with unequal parameters*, §25.1, unnumbered, p. 122.
Catalogue: rt-def-u-excellent-subset. -/
structure IsExcellent (u : MulAut W) (J : Set B) : Prop where
  /-- `u` is an automorphism of the Coxeter system: `u(S) = S`. -/
  image_range_simple : u '' Set.range cs.simple = Set.range cs.simple
  /-- `J` is `u`-stable. -/
  image_simple : u '' (cs.simple '' J) = cs.simple '' J
  /-- `W_J` is finite. -/
  finite : Finite (cs.parabolicSubgroup J)
  /-- `w₀^{J∪k}` conjugates `J` to itself, for every `k ∈ K`. -/
  conj_longest : ∀ k ∈ cs.relativeSimpleOrbits u J, ∀ hk : Finite (cs.parabolicSubgroup (J ∪ k)),
    MulAut.conj (cs.parabolicLongestElement (J ∪ k) hk) '' (cs.simple '' J) = cs.simple '' J

end CoxeterSystem

universe u₁ u₂

/-- `(W, S, L)` is in the quasisplit case: there are a Coxeter system `(W̃, S̃)` with `S̃` finite, a
diagram automorphism `ι` of it and an isomorphism `e : W ≃ W̃^ι` carrying `S` onto the longest
elements `w₀^I` of the finite parabolics `W̃_I`, `I` a `ι`-orbit, and `L` to `l̃|_{W̃^ι}`. The
universes of `B` and `W` are independent; `S̃` is indexed in the universe of `B`, `W̃` lies in that
of `W`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §16.2, unnumbered, p. 66.
Catalogue: rt-con-quasisplit-case-hecke-algebra-unequal-parameters. -/
structure CoxeterSystem.QuasisplitData {B : Type u₁} {W : Type u₂} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : W → ℕ) where
  /-- The index type of `S̃`. -/
  Btilde : Type u₁
  /-- The group `W̃`. -/
  Wtilde : Type u₂
  /-- The group structure of `W̃`. -/
  [group : Group Wtilde]
  /-- The Coxeter matrix of `(W̃, S̃)`. -/
  Mtilde : CoxeterMatrix Btilde
  /-- The Coxeter system `(W̃, S̃)`. -/
  cstilde : CoxeterSystem Mtilde Wtilde
  /-- `S̃` is finite. -/
  finite : Finite Btilde
  /-- The automorphism `ι`. -/
  ι : MulAut Wtilde
  /-- `ι(S̃) = S̃` and `ιⁿ = 1`, `n ≥ 1`. -/
  isDiagramAutomorphism : cstilde.IsDiagramAutomorphism ι
  /-- The identification `W ≃ W̃^ι`. -/
  equiv : W ≃* CoxeterSystem.fixedSubgroup ι
  /-- `S` corresponds to `{w₀^I ; I ∈ 𝒮}`. -/
  range_simple : Set.range (fun i ↦ (equiv (cs.simple i) : Wtilde)) =
    {w | ∃ (I : Set Btilde) (hI : I ∈ cstilde.finiteOrbitParabolics ι),
      w = cstilde.parabolicLongestElement I hI.2}
  /-- `L` corresponds to `l̃|_{W̃^ι}`. -/
  weight : ∀ w, L w = cstilde.quasisplitWeight ι (equiv w)

attribute [instance] CoxeterSystem.QuasisplitData.group

namespace Module.Basis

variable {W H : Type*} [Group W] [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)

open Classical in
/-- Lusztig's `a′(x) = a(yx)` for a chosen `y ∈ c₀` (independent of the choice, a result), where
`a` is the `a`-function of the basis `c`; `0` if `c₀ = ∅`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §25.2, unnumbered, p. 123.
Catalogue: rt-con-functions-l-u. -/
def lusztigAPrime (c₀ : Set W) (x : W) : ℤ :=
  if h : c₀.Nonempty then c.lusztigA (h.some * x) else 0

end Module.Basis
