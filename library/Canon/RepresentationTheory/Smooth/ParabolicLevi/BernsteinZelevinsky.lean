import Canon.RepresentationTheory.Smooth.LGroup.Length
import Canon.RepresentationTheory.Smooth.ParabolicInduction

noncomputable section

namespace Subgroup

variable {G : Type*} [Group G] (A : Subgroup G)

/-- The (relative) Weyl group `W = W_G = N_G(A₀)/Z_G(A₀)` of the subgroup `A₀` (the source: a
maximal split torus); `w ∈ W` acts on `G` by `g ↦ ẇgẇ⁻¹` through a representative `ẇ ∈ N_G(A₀)`.
See more: bernstein-zelevinsky-induced, 2.6.
See more: getz-hahn, §9.3, unnumbered.
Catalogue: nt-con-relative-weyl-group. -/
abbrev relativeWeylQuotient : Type _ :=
  normalizer (A : Set G) ⧸ (centralizer (A : Set G)).subgroupOf (normalizer (A : Set G))

/-- `W_M ⊆ W_G`: the image in `W` of `N_G(A₀) ∩ M` (`N_M(A₀)/Z_M(A₀)` for `Z_G(A₀) ≤ M`).
See more: bernstein-zelevinsky-induced, 2.6.
See more: getz-hahn, §9.3, unnumbered.
Catalogue: nt-con-relative-weyl-group. -/
def weylSubgroup (M : Subgroup G) : Subgroup A.relativeWeylQuotient :=
  (M.subgroupOf (normalizer (A : Set G))).map (QuotientGroup.mk' _)

/-- `W(M,N) = {w ∈ W | w(M) = N}`: the classes of the `ẇ ∈ N_G(A₀)` with `ẇMẇ⁻¹ = N`.
See more: bernstein-zelevinsky-induced, 2.6.
Catalogue: nt-def-association-class-of-levi-subgroups-and-cuspidal-data. -/
def weylTransporter (M N : Subgroup G) : Set A.relativeWeylQuotient :=
  {w | ∃ n : normalizer (A : Set G), (n : A.relativeWeylQuotient) = w ∧
    M.map (MulAut.conj (n : G) : G →* G) = N}

/-- `M ~ N`: the subgroups `M` and `N` are associated, `W(M,N) ≠ ∅`.
See more: bernstein-zelevinsky-induced, 2.6.
Catalogue: nt-def-association-class-of-levi-subgroups-and-cuspidal-data. -/
def IsWeylAssociate (M N : Subgroup G) : Prop :=
  (A.weylTransporter M N).Nonempty

/-- `W(M,*) = ⋃_{N ∈ S} W(M,N) = {w ∈ W | w(M) ∈ S}`, `S` the set of standard subgroups.
See more: bernstein-zelevinsky-induced, 2.8.
Catalogue: nt-def-w-m-and-l-m. -/
def weylTransporterStar (S : Set (Subgroup G)) (M : Subgroup G) : Set A.relativeWeylQuotient :=
  {w | ∃ N ∈ S, w ∈ A.weylTransporter M N}

/-- `l_L(M) = |W_L(M,*)/W_M|`, computed in `L`: the number of cosets `wW_M` of the `w ∈ W_L` with
`w(M)` standard and `≤ L`; `l(M)` is `L = ⊤`.
See more: bernstein-zelevinsky-induced, 2.8.
Catalogue: nt-def-w-m-and-l-m. -/
def weylCosetCount (S : Set (Subgroup G)) (L M : Subgroup G) : ℕ :=
  Nat.card
    ((QuotientGroup.mk : A.relativeWeylQuotient → A.relativeWeylQuotient ⧸ A.weylSubgroup M) ''
      (A.weylTransporterStar {K ∈ S | K ≤ L} M ∩ A.weylSubgroup L))

/-- `w : M → N` is elementary: `w ∈ W(M,N)` and some standard `L ≥ M, N` has `w ∈ W_L` and
`l_L(M) = 2`.
See more: bernstein-zelevinsky-induced, §2, unnumbered (step (2) of the proof preceding Lemma 2.17).
Catalogue: nt-def-elementary-map-between-standard-subgroups. -/
def IsElementaryWeylMap (S : Set (Subgroup G)) (M N : Subgroup G) (w : A.relativeWeylQuotient) :
    Prop :=
  w ∈ A.weylTransporter M N ∧ ∃ L ∈ S, M ≤ L ∧ N ≤ L ∧ w ∈ A.weylSubgroup L ∧
    A.weylCosetCount S L M = 2

end Subgroup

namespace Representation

variable {G V V' : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- `ρ ~ ρ'` for `ρ ∈ Alg M`, `ρ' ∈ Alg N`: `ρ' ≅ w(ρ)` for some `w ∈ W(M,N)`, `w(ρ)` the transport
of `ρ` along `m ↦ ẇmẇ⁻¹ : M ≃* N`.
See more: bernstein-zelevinsky-induced, 2.6.
Catalogue: nt-def-association-class-of-levi-subgroups-and-cuspidal-data. -/
def IsWeylAssociate (A M N : Subgroup G) (ρ : Representation ℂ M V)
    (ρ' : Representation ℂ N V') : Prop :=
  ∃ (n : Subgroup.normalizer (A : Set G)) (h : M.map (MulAut.conj (n : G) : G →* G) = N),
    Nonempty (ρ'.Equiv (ρ.comp ((MulEquiv.subgroupMap (MulAut.conj (n : G)) M).trans
      (MulEquiv.subgroupCongr h)).symm.toMonoidHom))

/-- The normalised Jacquet functor `r_{U,1}` of a parabolic triple `(P, L, U)`: `π_U = V/V(U)` with
`l ∈ L` acting by `δ_P^{-1/2}(l) π_U(l)` (`ι : L → P` the Levi embedding).
See more: bernstein-zelevinsky-induced, 2.12.
See more: bernstein-zelevinsky-induced, §2.14 (within the proof of Theorem 2.8).
Catalogue: nt-def-the-functor-f-w-attached-to-w-w-m-n, nt-con-the-additive-length-function-l. -/
def normalizedJacquet {P L : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [LocallyCompactSpace P] [Group L] (U : Subgroup P) [U.Normal] (ι : L →* P)
    (ρ : Representation ℂ P V) : Representation ℂ L (V ⧸ degenerateSubspace (ρ.comp U.subtype)) :=
  ((jacquetRep ρ U).twist (MeasureTheory.Measure.sqrtModularCharacter P)⁻¹).comp ι

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- `F_w(ρ) = I_{N,N'}(w(r_{M',M}(ρ)))` for `ẇ = n`, `M' = M ∩ ẇ⁻¹Nẇ`, `N' = ẇM'ẇ⁻¹ = w(M) ∩ N`;
`(P₁, M', ker π₁)` and `(P₂, N', ker π₂)` are the parabolic triples of `M'` in `M`, `N'` in `N`.
See more: bernstein-zelevinsky-induced, 2.12.
Catalogue: nt-def-the-functor-f-w-attached-to-w-w-m-n. -/
def geometricLemmaFactor (M N : Subgroup G) (n : G) (P₁ P₂ : Subgroup G) [LocallyCompactSpace P₁]
    [LocallyCompactSpace (P₂.subgroupOf N)] (hP₁ : P₁ ≤ M)
    (hM' : M ⊓ N.map (MulAut.conj n⁻¹ : G →* G) ≤ P₁)
    (π₁ : P₁ →* ↥(M ⊓ N.map (MulAut.conj n⁻¹ : G →* G))) (hP₂ : P₂ ≤ N)
    (π₂ : P₂ →* ↥((M ⊓ N.map (MulAut.conj n⁻¹ : G →* G)).map (MulAut.conj n : G →* G)))
    (ρ : Representation ℂ M V) :=
  (P₂.subgroupOf N).normalizedInduction (π₂.comp (Subgroup.subgroupOfEquivOfLe hP₂).toMonoidHom).ker
    (((normalizedJacquet π₁.ker (Subgroup.inclusion hM') (ρ.comp (Subgroup.inclusion hP₁))).comp
      (MulEquiv.subgroupMap (MulAut.conj n) _).symm.toMonoidHom).comp
      (QuotientGroup.lift _ (π₂.comp (Subgroup.subgroupOfEquivOfLe hP₂).toMonoidHom) le_rfl))

/-- `F_w` on intertwining maps: `T : ρ → ρ'` gives `F_w(T) : F_w(ρ) → F_w(ρ')`, the map `T` induces
on the `U₁`-coinvariants (`V(U₁)` goes into `V'(U₁)`), followed by `I_{N,N'}` on maps
(`Subgroup.normalizedInductionMap`).
See more: bernstein-zelevinsky-induced, 2.12.
Catalogue: nt-def-the-functor-f-w-attached-to-w-w-m-n. -/
def geometricLemmaFactorMap (M N : Subgroup G) (n : G) (P₁ P₂ : Subgroup G)
    [LocallyCompactSpace P₁] [LocallyCompactSpace (P₂.subgroupOf N)] (hP₁ : P₁ ≤ M)
    (hM' : M ⊓ N.map (MulAut.conj n⁻¹ : G →* G) ≤ P₁)
    (π₁ : P₁ →* ↥(M ⊓ N.map (MulAut.conj n⁻¹ : G →* G))) (hP₂ : P₂ ≤ N)
    (π₂ : P₂ →* ↥((M ⊓ N.map (MulAut.conj n⁻¹ : G →* G)).map (MulAut.conj n : G →* G)))
    {ρ : Representation ℂ M V} {ρ' : Representation ℂ M V'} (T : ρ.IntertwiningMap ρ') :
    (geometricLemmaFactor M N n P₁ P₂ hP₁ hM' π₁ hP₂ π₂ ρ).IntertwiningMap
      (geometricLemmaFactor M N n P₁ P₂ hP₁ hM' π₁ hP₂ π₂ ρ') :=
  (P₂.subgroupOf N).normalizedInductionMap _
    { toLinearMap := Submodule.mapQ _ _ T.toLinearMap (iSup_le fun K => Submodule.span_le.2 <| by
        rintro _ ⟨k, hk, v, rfl⟩
        exact Submodule.mem_iSup_of_mem K (Submodule.subset_span
          ⟨k, hk, T v, by
            simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
              IntertwiningMap.coe_toLinearMap, map_sub, T.isIntertwining]⟩))
      isIntertwining' := fun x => Submodule.linearMap_qext _ (LinearMap.ext fun v => by
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply, MonoidHom.comp_apply]
        generalize (MulEquiv.subgroupMap (MulAut.conj n) _).symm.toMonoidHom
          (QuotientGroup.lift _ (π₂.comp (Subgroup.subgroupOfEquivOfLe hP₂).toMonoidHom) le_rfl
            x) = l
        simp only [normalizedJacquet, MonoidHom.comp_apply, twist_apply, LinearMap.smul_apply,
          jacquetRep, map_smul]
        exact congrArg _ (congrArg Submodule.Quotient.mk
          (IntertwiningMap.isIntertwining _ _ T _ v))) }

open scoped Classical in
/-- `l'(π) = Σ_{L ~ M} l(r_{L,G}(π))`, over the `L i` (`i ∈ s`, standard, parabolic triples
`(P i, L i, ker π i)`) associated to `M`.
See more: bernstein-zelevinsky-induced, §2.14 (within the proof of Theorem 2.8).
Catalogue: nt-con-the-additive-length-function-l. -/
def associateJacquetLength {ι : Type*} (A : Subgroup G) (s : Finset ι) (L P : ι → Subgroup G)
    [∀ i, LocallyCompactSpace (P i)] (hL : ∀ i, L i ≤ P i) (π : ∀ i, P i →* L i)
    (M : Subgroup G) (ρ : Representation ℂ G V) : ℕ∞ :=
  ∑ i ∈ s with A.IsWeylAssociate (L i) M,
    (normalizedJacquet (π i).ker (Subgroup.inclusion (hL i)) (ρ.comp (P i).subtype)).length

/-- `(L_j, ρ)` is a cuspidal support of `ω`: `ω` irreducible, `L_j` standard, `ρ ∈ Irr L_j`
cuspidal (admissible, `r_{L_i,L_j}(ρ) = 0` for standard `L_i < L_j`, parabolic `P_i ∩ L_j`), and
`ω ∈ JH(I_{G,L_j}(ρ))` (a quotient of a subrepresentation).
See more: bernstein-zelevinsky-induced, 4.1.
Catalogue: nt-def-cuspidal-support. -/
def IsCuspidalSupport {ι : Type*} (S : Set ι) (L P : ι → Subgroup G)
    [∀ i, LocallyCompactSpace (P i)] (π : ∀ i, P i →* L i) (ω : Representation ℂ G V) (j : ι)
    (ρ : Representation ℂ (L j) V') : Prop :=
  ω.IsIrreducible ∧ j ∈ S ∧ ρ.IsIrreducible ∧ ρ.IsAdmissible ∧
    (∀ i ∈ S, L i < L j → degenerateSubspace
      ((ρ.comp (Subgroup.inclusion (inf_le_right : P i ⊓ L j ≤ L j))).comp
        ((π i).comp (Subgroup.inclusion (inf_le_left : P i ⊓ L j ≤ P i))).ker.subtype) = ⊤) ∧
    ∃ (W : Subrepresentation ((P j).normalizedInduction (π j).ker
        (ρ.comp (QuotientGroup.lift _ (π j) le_rfl))))
      (T : W.toRepresentation.IntertwiningMap ω), Function.Surjective T

end Representation
