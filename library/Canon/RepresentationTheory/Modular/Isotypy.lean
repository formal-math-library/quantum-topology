import Canon.RepresentationTheory.FiniteGroup.PerfectIsometry
import Canon.RepresentationTheory.FiniteGroup.Vertex


open MonoidAlgebra

universe u uG uH

variable {O : Type u} {k : Type*} [CommRing O] [CommRing k] (π : O →+* k) (ℓ : ℕ) {G : Type uG}
  {H : Type uH} [Group G] [Group H]

structure BrauerPair (e : O[G]) where
  P : Subgroup G
  block : O[Subgroup.centralizer (P : Set G)]
  isPGroup : IsPGroup ℓ P
  isBlockIdempotent : IsBlockIdempotent block
  brauer_mul : brauerMap P _ (mapRingHom G π e) * mapRingHom _ π block = mapRingHom _ π block
  ne_zero : mapRingHom _ π block ≠ 0

namespace BrauerPair
variable {π ℓ} {e : O[G]}

def IsConj (g : G) (s t : BrauerPair π ℓ e) : Prop :=
  t.P = s.P.map (MulAut.conj g).toMonoidHom ∧
    mapDomain Subtype.val t.block = of O G g * mapDomain Subtype.val s.block * of O G g⁻¹

def NormalLE (s t : BrauerPair π ℓ e) : Prop :=
  s.P ≤ t.P ∧ (s.P.subgroupOf t.P).Normal ∧
    (∀ u ∈ t.P, of O G u * mapDomain Subtype.val s.block * of O G u⁻¹ =
      mapDomain Subtype.val s.block) ∧
    brauerMap t.P _ (mapRingHom G π (mapDomain Subtype.val s.block)) * mapRingHom _ π t.block =
      mapRingHom _ π t.block

instance : LE (BrauerPair π ℓ e) := ⟨Relation.ReflTransGen NormalLE⟩

def transporter (s t : BrauerPair π ℓ e) : Set G := {g | ∃ s', IsConj g s s' ∧ s' ≤ t}

def fusionMaps {D : Type*} [Group D] (j : D →* G) (s t : BrauerPair π ℓ e) : Set (D → D) :=
  {φ | ∃ g ∈ s.transporter t, ∀ u, j u ∈ s.P → j (φ u) = g * j u * g⁻¹}

end BrauerPair

def ControlsBrauerPairFusion (K : Subgroup G) (f : O[K]) (e : O[G]) : Prop :=
  ∃ γ : BrauerPair π ℓ f → BrauerPair π ℓ e, Function.Injective γ ∧
    (∀ s, (γ s).P = s.P.map K.subtype) ∧
    (∀ (h : K) s t, s.IsConj h t → (γ s).IsConj (h : G) (γ t)) ∧
    (∀ t, ∃ g s, (γ s).IsConj g t) ∧
    (∀ s s' g, (γ s).IsConj g (γ s') →
      ∃ h : K, ∃ z ∈ Subgroup.centralizer ((γ s).P : Set G), g = h * z) ∧
    ∀ s s', γ s' ≤ γ s ↔ s' ≤ s

structure FusionHypotheses (e : O[G]) (f : O[H]) where
  D : Subgroup G
  ι : D →* H
  injective : Function.Injective ι
  isBlockG : IsBlockIdempotent e
  isBlockH : IsBlockIdempotent f
  isDefectG : IsDefectGroup isBlockG D
  isDefectH : IsDefectGroup isBlockH ι.range
  pairG : Subgroup D → BrauerPair π ℓ e
  pairH : Subgroup D → BrauerPair π ℓ f
  pairG_P (P : Subgroup D) : (pairG P).P = P.map D.subtype
  pairH_P (P : Subgroup D) : (pairH P).P = P.map ι
  pairG_le (P : Subgroup D) : pairG P ≤ pairG ⊤
  pairH_le (P : Subgroup D) : pairH P ≤ pairH ⊤
  fusionMaps_eq (P Q : Subgroup D) :
    (pairG P).fusionMaps D.subtype (pairG Q) = (pairH P).fusionMaps ι (pairH Q)

structure BrauerElement (e : O[G]) extends BrauerPair π ℓ e where
  x : G
  P_eq : P = Subgroup.zpowers x

open scoped Classical in
noncomputable def decompositionMap (K : Type*) [Field K] [Algebra O K] (x : G) {P : Subgroup G}
    (ε : O[Subgroup.centralizer (P : Set G)]) :
    (G → K) →ₗ[K] (Subgroup.centralizer (P : Set G) → K) where
  toFun α c := if IsPRegular ℓ c then ε.coeff.sum fun d a => algebraMap O K a * α (x * c * d)
    else 0
  map_add' α β := by
    funext c; simp only [Pi.add_apply]; split_ifs <;> simp only [mul_add, Finsupp.sum_add, add_zero]
  map_smul' r α := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun d _ => by ring
    · rw [mul_zero]

open scoped Classical in
/-- The linear extension of a perfect isometry `I : R_K(H,f) → R_K(G,e)`: the only linear map that
is `I` on the characters of `f` and `0` on the functions orthogonal to them. In characteristic `0`
there is always one. If moreover `K` is large enough for `H`, as in the source, then the characters
span the class functions of `f`, and it is the only linear extension of `I` to these. (In positive
characteristic, when there is no such map or more than one, it is the map `I_μ` of a perfect `μ`
that induces `I`.)
See more: Broué, *Isométries parfaites, types de blocs, catégories dérivées*, §4, unnumbered (the
linear extension of `I` to class functions, in the definition of an isotypy). -/
noncomputable def PerfectIsometry.linearExtension {K : Type*} [Field K] [Fintype G] [Fintype H]
    {O' : Subring K} {p : ℕ} {e : K[G]} {f : K[H]} (I : PerfectIsometry O' p e f) :
    (H → K) →ₗ[K] (G → K) :=
  if h : ∃! L : (H → K) →ₗ[K] (G → K), (∀ β : blockCharacters f, L β = (I.toAddEquiv β : G → K)) ∧
      ∀ β, (∀ χ ∈ blockCharacters f, classFunctionInner χ β = 0) → L β = 0 then h.choose
  else bimoduleInduction I.exists_perfect_character.choose

open scoped Classical

variable [Fintype G] [Fintype H]

namespace FusionHypotheses
variable {π ℓ} {e : O[G]} {f : O[H]} (hyp : FusionHypotheses π ℓ e f) (K : Type*) [Field K]
  [Algebra O K]

def autEF (P : Subgroup hyp.D) : Set (MulAut P) :=
  {σ | ∃ φ ∈ (hyp.pairG P).fusionMaps hyp.D.subtype (hyp.pairG P), ∀ u : P, (σ u : hyp.D) = φ u}

structure LocalSystem (I : blockClassFunctions (mapRingHom H (algebraMap O K) f) →ₗ[K]
    blockClassFunctions (mapRingHom G (algebraMap O K) e)) where
  map (P : Subgroup hyp.D) : IsCyclic P →
    blockClassFunctionsRegular ℓ (mapRingHom _ (algebraMap O K) (hyp.pairH P).block) →ₗ[K]
      blockClassFunctionsRegular ℓ (mapRingHom _ (algebraMap O K) (hyp.pairG P).block)
  comm (P : Subgroup hyp.D) (hP : IsCyclic P) (u : hyp.D) (hu : P = Subgroup.zpowers u) (β)
    (hβ : decompositionMap ℓ K (hyp.ι u) (hyp.pairH P).block β.1 ∈
      blockClassFunctionsRegular ℓ (mapRingHom _ (algebraMap O K) (hyp.pairH P).block)) :
    decompositionMap ℓ K (u : G) (hyp.pairG P).block (I β).1 = (map P hP ⟨_, hβ⟩).1

def IsFusionCompatible (I : blockClassFunctions (mapRingHom H (algebraMap O K) f) →ₗ[K]
    blockClassFunctions (mapRingHom G (algebraMap O K) e)) : Prop :=
  Nonempty (hyp.LocalSystem K I)

structure Isotypy extends PerfectIsometry (algebraMap O K).range ℓ (mapRingHom G (algebraMap O K) e)
    (mapRingHom H (algebraMap O K) f) where
  localIso (P : Subgroup hyp.D) : IsCyclic P → PerfectIsometry (algebraMap O K).range ℓ
    (mapRingHom _ (algebraMap O K) (hyp.pairG P).block)
    (mapRingHom _ (algebraMap O K) (hyp.pairH P).block)
  comm (P : Subgroup hyp.D) (hP : IsCyclic P) (u : hyp.D) : P = Subgroup.zpowers u →
    ∀ β ∈ blockClassFunctions (mapRingHom H (algebraMap O K) f),
      decompositionMap ℓ K (u : G) (hyp.pairG P).block (toPerfectIsometry.linearExtension β) =
        (localIso P hP).linearExtension (decompositionMap ℓ K (hyp.ι u) (hyp.pairH P).block β)
  localIso_bot (hP : IsCyclic (⊥ : Subgroup hyp.D)) :
    ∀ β ∈ blockClassFunctions (mapRingHom H (algebraMap O K) f),
      (localIso ⊥ hP).linearExtension (β ∘ Subtype.val) =
        toPerfectIsometry.linearExtension β ∘ Subtype.val

structure RecursiveIsotypy where
  iso (P : Subgroup hyp.D) : PerfectIsometry (algebraMap O K).range ℓ
    (mapRingHom _ (algebraMap O K) (hyp.pairG P).block)
    (mapRingHom _ (algebraMap O K) (hyp.pairH P).block)
  comm (P : Subgroup hyp.D) (x : hyp.D) : x ∈ Subgroup.centralizer (P : Set hyp.D) →
    ∀ β ∈ blockClassFunctions (mapRingHom _ (algebraMap O K) (hyp.pairH P).block),
      decompositionMap ℓ K (x : G) (hyp.pairG (P ⊔ Subgroup.zpowers x)).block
          (Function.extend Subtype.val ((iso P).linearExtension β) 0) =
        (iso (P ⊔ Subgroup.zpowers x)).linearExtension (decompositionMap ℓ K (hyp.ι x)
          (hyp.pairH (P ⊔ Subgroup.zpowers x)).block (Function.extend Subtype.val β 0))

def IsConjBrauerElement (a : BrauerElement π ℓ e) (b : BrauerElement π ℓ f) : Prop :=
  ∃ z : hyp.D, (∃ g : G, g * a.x * g⁻¹ = z ∧ a.IsConj g (hyp.pairG (Subgroup.zpowers z))) ∧
    ∃ h : H, h * b.x * h⁻¹ = hyp.ι z ∧ b.IsConj h (hyp.pairH (Subgroup.zpowers z))

structure FusionCompatibleEquivalence where
  equiv : ModuleCat.{max u uH} hyp.isBlockH.isIdempotentElem.Corner ≌
    ModuleCat.{max u uG} hyp.isBlockG.isIdempotentElem.Corner
  M : ModuleCat.{max u uG} O
  ρ : Representation O (G × H) M
  V : ModuleCat.{u} O
  τ : Representation O (hyp.D.subtype.prod hyp.ι).range V
  free : Module.Free O V
  finite : Module.Finite O V
  isEndopermutation : τ.IsEndopermutation
  isVertex_source : τ.IsVertex ⊤
  isSource : ρ.IsSource (hyp.D.subtype.prod hyp.ι).range τ
  isIndecomposable : ρ.IsIndecomposable
  left_one : Representation.asAlgebraHom (ρ.comp (MonoidHom.inl G H)) e = 1
  right_one : f.coeff.sum (fun h a => a • ρ (1, h⁻¹)) = 1
  link : equiv.functor.obj (ModuleCat.of _ hyp.isBlockH.isIdempotentElem.Corner) ≃+ M
  link_left (c : hyp.isBlockG.isIdempotentElem.Corner) (x) :
    link (c • x) = Representation.asAlgebraHom (ρ.comp (MonoidHom.inl G H)) c.1 (link x)
  link_right (c : hyp.isBlockH.isIdempotentElem.Corner) (x) :
    link ((equiv.functor.map (ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ c))).hom x) =
      c.1.coeff.sum (fun h a => a • ρ (1, h⁻¹)) (link x)

end FusionHypotheses

def SameType (K : Type*) [Field K] [Algebra O K] (e : O[G]) (f : O[H]) : Prop :=
  ∃ hyp : FusionHypotheses π ℓ e f, Nonempty (hyp.Isotypy K)

def MonoidAlgebra.IsSimilarBlockPair (e : O[G]) (f : O[H]) : Prop :=
  ∃ hyp : FusionHypotheses π ℓ e f, Nonempty (FusionHypotheses.FusionCompatibleEquivalence hyp)

def IsNilpotentBlock (e : O[G]) : Prop :=
  IsBlockIdempotent e ∧ ∀ s : BrauerPair π ℓ e, ∀ g ∈ s.transporter s,
    ∃ n : ℕ, g ^ ℓ ^ n ∈ Subgroup.centralizer (s.P : Set G)

structure NilpotentBlockIsometry (K : Type*) [Field K] [Algebra O K] {e : O[G]} {D₀ : Subgroup G}
    (hyp : FusionHypotheses π ℓ e (1 : O[D₀])) extends hyp.Isotypy K where
  isNilpotentBlock : IsNilpotentBlock π ℓ e
  χ : FDRep K G
  simple : CategoryTheory.Simple χ
  mem_block : Representation.asAlgebraHom χ.ρ (mapRingHom G (algebraMap O K) e) = 1
  isRational (g : G) : χ.character g ∈
    Subfield.closure {ζ : K | ∃ n : ℕ, 0 < n ∧ n.Coprime ℓ ∧ ζ ^ n = 1}
  height_eq_zero : χ.height ℓ (mapRingHom G (algebraMap O K) e) = 0
  map_one (η : blockCharacters (mapRingHom D₀ (algebraMap O K) 1)) :
    (η : D₀ → K) = 1 → (toAddEquiv η : G → K) = χ.character
  decomposition (u : hyp.D) (η : blockCharacters (mapRingHom D₀ (algebraMap O K) 1)) :
    decompositionMap ℓ K (u : G) (hyp.pairG (Subgroup.zpowers u)).block (toAddEquiv η) =
      η.1 (hyp.ι u) •
        decompositionMap ℓ K (u : G) (hyp.pairG (Subgroup.zpowers u)).block χ.character
  localOne (P : Subgroup hyp.D) (hP : IsCyclic P) : ∃ (Δ : ℤˣ) (V : FDRep K (Subgroup.centralizer
      ((hyp.pairG P).P : Set G))), CategoryTheory.Simple V ∧
    V.height ℓ (mapRingHom _ (algebraMap O K) (hyp.pairG P).block) = 0 ∧
    Representation.asAlgebraHom V.ρ (mapRingHom _ (algebraMap O K) (hyp.pairG P).block) = 1 ∧
    (∀ c, V.character c ∈ Subfield.closure {ζ : K | ∃ n : ℕ, 0 < n ∧ n.Coprime ℓ ∧ ζ ^ n = 1}) ∧
    (∀ η : blockCharacters (mapRingHom _ (algebraMap O K) (hyp.pairH P).block), η.1 = 1 →
      ((localIso P hP).toAddEquiv η).1 = (Δ : ℤ) • V.character) ∧
    ∀ u : hyp.D, u ∈ Subgroup.centralizer (P : Set hyp.D) →
      ∀ η : blockCharacters (mapRingHom _ (algebraMap O K) (hyp.pairH P).block),
        decompositionMap ℓ K (u : G) (hyp.pairG (P ⊔ Subgroup.zpowers u)).block
            (Function.extend Subtype.val ((localIso P hP).toAddEquiv η).1 0) =
          (Function.extend Subtype.val η.1 0 (hyp.ι u) * ((Δ : ℤ) : K)) •
            decompositionMap ℓ K (u : G) (hyp.pairG (P ⊔ Subgroup.zpowers u)).block
              (Function.extend Subtype.val V.character 0)
