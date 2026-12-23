import Canon.RepresentationTheory.GeometricLanglands.DrinfeldCompactification
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.CategoryTheory.Core

noncomputable section

universe u
open CategoryTheory Limits

namespace AlgebraicGeometry.Drinfeld

open Laumon

variable {X S : Scheme.{u}} (p : X ⟶ S) (T : Over S)

/-- `X^(d)(T)`: closed subschemes `D ⊂ X_T` finite over `T` with `pr_* O_D` locally free of rank
`d`, the relative effective divisors of degree `d` (for a smooth curve, `T`-points of `X^(d)`).
See more: gaitsgory-vanishing-conjecture, §4.9, unnumbered.
Catalogue: rt-def-stratum-dq-k-classifying-pl-cker-data-marked-divisors. -/
def effectiveDivisors (d : ℕ) : Set (family p T).IdealSheafData :=
  {D | IsFinite (D.subschemeι ≫ pullback.snd p T.hom) ∧ IsLocallyFreeWithRank (fun _ ↦ d)
    ((Scheme.Modules.pushforward (D.subschemeι ≫ pullback.snd p T.hom)).obj
      (SheafOfModules.unit D.subscheme.ringCatSheaf))}

/-- The sections `img` of `N` are cut out by `D`: on every affine `V` they span `I_D(V) N(V)`.
See more: gaitsgory-vanishing-conjecture, §4.9, unnumbered.
Catalogue: rt-def-stratum-dq-k-classifying-pl-cker-data-marked-divisors. -/
def IsCutOut {Y : Scheme.{u}} {N : Y.Modules} (img : ∀ V : Y.Opens, Set Γ(N, V))
    (D : Y.IdealSheafData) : Prop :=
  ∀ V : Y.affineOpens,
    Submodule.span Γ(Y, V) (img V) = D.ideal V • (⊤ : Submodule Γ(Y, V) Γ(N, V))

/-- `Q_{k,ex}(T)` twisted by `L`: the data `(E = M^*, κ_1^*, …, κ_k^*)` of `Q_k` with the Plücker
relations, `κ_i^*` fibrewise nonzero for `i < k` only: the last map `κ_k` may vanish.
See more: gaitsgory-vanishing-conjecture, §4.1, unnumbered.
Catalogue: rt-def-stacks-q-k-ex-forgetful-maps-between-q-k-tower. -/
structure PluckerDataEx (L : ℕ → (family p T).Modules) (n k : ℕ) : Type (u + 1) where
  /-- `E = M^*`. -/ dual : (family p T).Modules
  dual_rank : IsLocallyFreeWithRank (fun _ ↦ n) dual
  /-- `κ_i^*`. -/ kappa (i : ℕ) (hi : 0 < i) (hk : i ≤ k) : dual.AlternatingHom (L i) i
  nonzero (i hi) (hk : i < k) : (kappa i hi hk.le).IsFibrewiseNonzero (pullback.snd p T.hom)
  plucker (V : (family p T).Opens) : IsAffineOpen V →
    AlternatingMap.IsPlucker (N := fun i ↦ Γ(L i, V)) k fun i hi hk ↦ (kappa i hi hk).app V

/-- Gaitsgory's `Q_{k,ex}(T)`: `κ_i^* : Λ^i M^* → Ω^{-(n-1)-⋯-(n-i)}`, `κ_k` allowed to vanish.
See more: gaitsgory-vanishing-conjecture, §4.1, unnumbered.
Catalogue: rt-def-stacks-q-k-ex-forgetful-maps-between-q-k-tower. -/
abbrev InterpolatingQEx (ω : X.CharacterLineBundles ℤ) (n k : ℕ) : Type (u + 1) :=
  PluckerDataEx p T (fun i ↦ family.const p T (ω.line (-(pluckerDegree n i : ℤ)))) n k

/-- Drinfeld's `Bun'_n(T)`: `M` of rank `n` with `κ_1 : Ω^{n-1} → M` injective on every fibre
(`κ_1^* : M^* → Ω^{1-n}` fibrewise nonzero), the member `Q_1` of the tower. Laumon's `M'_n`
(pairs `{L, s}`, `s : Ω^{n-1} ↪ L` with `T`-flat cokernel) is the same stack.
See more: gaitsgory-vanishing-conjecture, §4.1, unnumbered.
Catalogue: rt-def-drinfeld-compactification-moduli-rank-n-bundles. -/
abbrev BunPrime (ω : X.CharacterLineBundles ℤ) (n : ℕ) : Type (u + 1) :=
  InterpolatingQ p T ω n 1

/-- `^dQ_k(T)`: a point of `Q_k(T)` with `D_i ∈ X^(d_i)(T)` cutting out `κ_i^*`, i.e.
`κ_i : Ω^{(n-1)+⋯+(n-i)}(D_i) ↪ Λ^i M` is an injective bundle map (`κ_i^*` onto `I_{D_i} Ω^{-⋯}`).
See more: gaitsgory-vanishing-conjecture, §4.9, unnumbered.
Catalogue: rt-def-stratum-dq-k-classifying-pl-cker-data-marked-divisors. -/
structure PluckerStratum (ω : X.CharacterLineBundles ℤ) (n : ℕ) {k : ℕ} (d : Fin k → ℕ)
    extends InterpolatingQ p T ω n k where
  /-- `D_i`. -/ divisor : Fin k → (family p T).IdealSheafData
  divisor_mem (j) : divisor j ∈ effectiveDivisors p T (d j)
  cutOut (j : Fin k) :
    IsCutOut (fun V ↦ Set.range ((kappa (j + 1) (Nat.succ_pos j) j.isLt).app V)) (divisor j)

/-- `(D_1, …, D_k) ∈ X^(d)(T)` with `D'_i = D_i - D_{i-1}` effective (`D_i = D'_i + D_{i-1}`,
`D_0 = 0`) and `D'_{i+1} - D'_i` effective (`I_{D'_{i+1}} ≤ I_{D'_i}`).
See more: gaitsgory-vanishing-conjecture, §4.12, unnumbered.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
structure DivisorChain {k : ℕ} (d : Fin k → ℕ) where
  /-- `D_i`. -/ div : Fin k → (family p T).IdealSheafData
  div_mem (j) : div j ∈ effectiveDivisors p T (d j)
  /-- `D'_i`. -/ diff : Fin k → (family p T).IdealSheafData
  div_zero (h : 0 < k) : div ⟨0, h⟩ = diff ⟨0, h⟩
  div_succ (j : ℕ) (h : j + 1 < k) : div ⟨j + 1, h⟩ = diff ⟨j + 1, h⟩ * div ⟨j, by omega⟩
  diff_mono (j : ℕ) (h : j + 1 < k) : diff ⟨j + 1, h⟩ ≤ diff ⟨j, by omega⟩

variable {p T} in
/-- `D'_k`, the last difference; `0` (the empty divisor) for the empty string.
See more: gaitsgory-vanishing-conjecture, §4.12, unnumbered.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
def DivisorChain.last {k : ℕ} {d : Fin k → ℕ} (c : DivisorChain p T d) :
    (family p T).IdealSheafData :=
  if h : 0 < k then c.diff ⟨k - 1, by omega⟩ else ⊤

/-- `(D; M', Ω^b(D'_k) → M')`: divisor data, `M'` of rank `r`, and a map to `M'` from
`N ≅ Ω^b(D'_k)`, a line bundle `N` with `s : Ω^b → N` cut out by `D'_k`.
See more: gaitsgory-vanishing-conjecture, §4.12, unnumbered.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
structure TwistedMap (ω : X.CharacterLineBundles ℤ) (r : ℕ) (b : ℤ) {k : ℕ} (d : Fin k → ℕ) where
  /-- `(D_1, …, D_k)`. -/ chain : DivisorChain p T d
  /-- `M'`. -/ bundle : (family p T).Modules
  bundle_rank : IsLocallyFreeWithRank (fun _ ↦ r) bundle
  /-- `N ≅ Ω^b(D'_k)`. -/ line : (family p T).Modules
  line_rank : IsLocallyFreeWithRank (fun _ ↦ 1) line
  /-- `Ω^b ⊂ Ω^b(D'_k)`. -/ sec : family.const p T (ω.line b) ⟶ line
  sec_cut : IsCutOut (fun V ↦ Set.range (sec.app V)) chain.last
  /-- `Ω^b(D'_k) → M'`. -/ map : line ⟶ bundle

/-- A flag `0 = M_0 ⊂ ⋯ ⊂ M_s ⊂ M` of subbundles, `M_i/M_{i-1} ≅ Ω^{n-i}(D'_i)`, as the extensions
`0 → M_{j+1}/M_j → M/M_j → M/M_{j+1} → 0` (`Q_i = M/M_i` of rank `n - i`, `Q_0 = M`), divisor data
of length `k ≥ s`, and a map `Ω^b(D'_k) → M/M_s`.
See more: gaitsgory-vanishing-conjecture, §4.12, unnumbered.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
structure FlagTower (ω : X.CharacterLineBundles ℤ) (n : ℕ) {k : ℕ} (d : Fin k → ℕ) (s : ℕ)
    (hs : s ≤ k) (b : ℤ) where
  /-- `(D_1, …, D_k)`. -/ chain : DivisorChain p T d
  /-- `M/M_i`. -/ quot : Fin (s + 1) → (family p T).Modules
  quot_rank (i : Fin (s + 1)) : IsLocallyFreeWithRank (fun _ ↦ n - i) (quot i)
  /-- `M_{j+1}/M_j`. -/ gr : Fin s → (family p T).Modules
  gr_rank (j) : IsLocallyFreeWithRank (fun _ ↦ 1) (gr j)
  /-- `Ω^{n-j-1} ⊂ M_{j+1}/M_j`. -/
  grSec (j : Fin s) : family.const p T (ω.line ((n : ℤ) - (j + 1 : ℕ))) ⟶ gr j
  grSec_cut (j) : IsCutOut (fun V ↦ Set.range ((grSec j).app V)) (chain.diff (j.castLE hs))
  /-- `M_{j+1}/M_j ↪ M/M_j`. -/ ι (j : Fin s) : gr j ⟶ quot j.castSucc
  /-- `M/M_j ↠ M/M_{j+1}`. -/ π (j : Fin s) : quot j.castSucc ⟶ quot j.succ
  zero (j) : ι j ≫ π j = 0
  exact (j) : (ShortComplex.mk (ι j) (π j) (zero j)).ShortExact
  /-- `N ≅ Ω^b(D'_k)`. -/ line : (family p T).Modules
  line_rank : IsLocallyFreeWithRank (fun _ ↦ 1) line
  /-- `Ω^b ⊂ Ω^b(D'_k)`. -/ sec : family.const p T (ω.line b) ⟶ line
  sec_cut : IsCutOut (fun V ↦ Set.range (sec.app V)) chain.last
  /-- `Ω^b(D'_k) → M/M_s`. -/ map : line ⟶ quot (Fin.last s)

/-- `^dQ'_{k+1,ex}(T) ⊂ Q_{k+1,ex}(T)` in Plücker form: a point of `Q_{k+1,ex}`, divisor data
`(D_1, …, D_k)` (`D'_i`, `D'_{i+1} - D'_i` effective) with `D_i` cutting out `κ_i^*` for `i ≤ k`,
and `κ̃_{k+1} : Ω^{n-k-1}(-D_k) → M/M_k` factoring through `Ω^{n-k-1}(D'_k)`; dually, the values
of `κ_{k+1}^*` lie in `I_{D_k} I_{D'_k} Ω^{-(n-1)-⋯-(n-k-1)}` (`D_0 = D'_0 = 0`).
See more: gaitsgory-vanishing-conjecture, §4.12, unnumbered.
Catalogue: rt-def-closed-substack-dq-k-1-ex-effective-divisor-difference-type. -/
structure PluckerStratumPrimeEx (ω : X.CharacterLineBundles ℤ) (n : ℕ) {k : ℕ} (d : Fin k → ℕ)
    extends InterpolatingQEx p T ω n (k + 1) where
  /-- `(D_1, …, D_k)`. -/ chain : DivisorChain p T d
  cutOut (j : Fin k) :
    IsCutOut (fun V ↦ Set.range ((kappa (j + 1) (Nat.succ_pos j) (by omega)).app V)) (chain.div j)
  factor (V : (family p T).affineOpens) (v : Fin (k + 1) → Γ(dual, V)) :
    (kappa (k + 1) k.succ_pos le_rfl).app V v ∈
      ((if h : 0 < k then chain.div ⟨k - 1, by omega⟩ else ⊤) * chain.last).ideal V •
        (⊤ : Submodule Γ(family p T, V) _)

/-- `^dQ'_k(T) = ^dQ'_{k,ex}(T) ∩ Q_k(T) ⊂ ^dQ_k(T)` in Plücker form, `k ≥ 1`: a point of `^dQ_k`
whose divisors `(D_1, …, D_k)` are divisor data (`D'_i`, `D'_{i+1} - D'_i` effective). The
factorisation of `κ̃_k` through `Ω^{n-k}(D'_k)` is automatic, `κ_k^*` being cut out by `D_k`
(`k = 0`: junk, all of `Q_0`).
See more: gaitsgory-vanishing-conjecture, §5.2, unnumbered.
Catalogue: rt-def-closed-substack-dq-k. -/
structure PluckerStratumPrime (ω : X.CharacterLineBundles ℤ) (n : ℕ) {k : ℕ} (d : Fin k → ℕ)
    extends PluckerStratum p T ω n d where
  /-- `(D_1, …, D_k)` with `D'_i`. -/ chain : DivisorChain p T d
  chain_div : chain.div = divisor

variable {p T} {L : ℕ → (family p T).Modules} {n k : ℕ} {ω : X.CharacterLineBundles ℤ}
  {d : Fin k → ℕ}

/-- An isomorphism of points of `Q_{k,ex}(T)`: `E ≅ E'` carrying each `κ'_i` to `κ_i`.
See more: gaitsgory-vanishing-conjecture, §4.1, unnumbered.
Catalogue: rt-def-stacks-q-k-ex-forgetful-maps-between-q-k-tower. -/
@[ext]
structure PluckerDataEx.Hom (q q' : PluckerDataEx p T L n k) where
  /-- `E ≅ E'`. -/ iso : q.dual ≅ q'.dual
  comm (i hi hk) (U : (family p T).Opens) (v : Fin i → Γ(q.dual, U)) :
    (q'.kappa i hi hk).app U (fun j ↦ iso.hom.app U (v j)) = (q.kappa i hi hk).app U v

/-- `Q_{k,ex}(T)` is a groupoid.
See more: gaitsgory-vanishing-conjecture, §4.1, unnumbered.
Catalogue: rt-def-stacks-q-k-ex-forgetful-maps-between-q-k-tower. -/
instance PluckerDataEx.instGroupoid : Groupoid (PluckerDataEx p T L n k) where
  Hom := PluckerDataEx.Hom
  id _ := ⟨Iso.refl _, fun _ _ _ _ _ ↦ rfl⟩
  comp φ ψ := ⟨φ.iso ≪≫ ψ.iso, fun i hi hk U v ↦ (ψ.comm i hi hk U _).trans (φ.comm i hi hk U v)⟩
  inv φ := ⟨φ.iso.symm, fun i hi hk U v ↦ by
    rw [← φ.comm i hi hk U]; congr 1; funext j
    exact congrArg (fun f ↦ Scheme.Modules.Hom.app f U (v j)) φ.iso.inv_hom_id⟩
  id_comp φ := PluckerDataEx.Hom.ext (Iso.refl_trans _)
  comp_id φ := PluckerDataEx.Hom.ext (Iso.trans_refl _)
  assoc _ _ _ := PluckerDataEx.Hom.ext (Iso.trans_assoc _ _ _)
  inv_comp φ := PluckerDataEx.Hom.ext (Iso.symm_self_id _)
  comp_inv φ := PluckerDataEx.Hom.ext (Iso.self_symm_id _)

/-- The open embedding `Q_k ⊂ Q_{k,ex}`, the locus where `κ_k` is fibrewise nonzero.
See more: gaitsgory-vanishing-conjecture, §4.1, unnumbered.
Catalogue: rt-def-stacks-q-k-ex-forgetful-maps-between-q-k-tower. -/
def PluckerData.toEx : PluckerData p T L n k ⥤ PluckerDataEx p T L n k where
  obj q := ⟨q.dual, q.dual_rank, q.kappa, fun i hi _ ↦ q.nonzero i hi (by omega), q.plucker⟩
  map f := PluckerDataEx.Hom.mk (PluckerData.Hom.iso f)
    fun i hi _ ↦ PluckerData.Hom.comm f i hi (by omega)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `π_{k+1,ex,k} : Q_{k+1,ex} → Q_k`, forgetting `κ_{k+1}`.
See more: gaitsgory-vanishing-conjecture, §4.1, unnumbered.
Catalogue: rt-def-stacks-q-k-ex-forgetful-maps-between-q-k-tower. -/
def PluckerDataEx.forget : PluckerDataEx p T L n (k + 1) ⥤ PluckerData p T L n k where
  obj q := ⟨q.dual, q.dual_rank, fun i hi _ ↦ q.kappa i hi (by omega),
    fun i hi _ ↦ q.nonzero i hi (by omega), fun V hV ↦ by
      intro a b hb hba ha m hm hm0 v w
      exact q.plucker V hV a b hb hba (by omega) m hm hm0 v w⟩
  map f := PluckerData.Hom.mk (PluckerDataEx.Hom.iso f)
    fun i hi _ ↦ PluckerDataEx.Hom.comm f i hi (by omega)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `π_{k+1,k} : Q_{k+1} → Q_k`, forgetting `κ_{k+1}`: `Q_{k+1} ⊂ Q_{k+1,ex} → Q_k`.
See more: gaitsgory-vanishing-conjecture, §4.1, unnumbered.
Catalogue: rt-def-stacks-q-k-ex-forgetful-maps-between-q-k-tower. -/
def PluckerData.forget : PluckerData p T L n (k + 1) ⥤ PluckerData p T L n k :=
  PluckerData.toEx ⋙ PluckerDataEx.forget

/-- `π : Bun'_n → Bun_n`, forgetting `κ_1`: the map `Q_1 → Q_0`, `(E, κ_1^*) ↦ E` (`E = M^*`),
stated at any twist `L` (`Bun'_n = BunPrime` is the twist `Ω^{-(n-1)-⋯}`).
See more: gaitsgory-vanishing-conjecture, §4.1, unnumbered.
Catalogue: rt-def-drinfeld-compactification-moduli-rank-n-bundles. -/
def BunPrime.proj : PluckerData p T L n 1 ⥤ PluckerData p T L n 0 :=
  PluckerData.forget

/-- `^dQ_k(T)` is the full subgroupoid of `Q_k(T)` on its points (the `D_i` are determined).
See more: gaitsgory-vanishing-conjecture, §4.9, unnumbered.
Catalogue: rt-def-stratum-dq-k-classifying-pl-cker-data-marked-divisors. -/
instance PluckerStratum.instGroupoid : Groupoid (PluckerStratum p T ω n d) :=
  inferInstanceAs (Groupoid (InducedCategory (InterpolatingQ p T ω n k)
    PluckerStratum.toPluckerData))

/-- The natural map `^dQ_k → Q_k`.
See more: gaitsgory-vanishing-conjecture, §4.9, unnumbered.
Catalogue: rt-def-stratum-dq-k-classifying-pl-cker-data-marked-divisors. -/
def PluckerStratum.toQ : PluckerStratum p T ω n d ⥤ InterpolatingQ p T ω n k :=
  inducedFunctor PluckerStratum.toPluckerData

/-- `^dQ'_{k+1,ex}(T)` is the full subgroupoid of `Q_{k+1,ex}(T)` on its points.
See more: gaitsgory-vanishing-conjecture, §4.12, unnumbered.
Catalogue: rt-def-closed-substack-dq-k-1-ex-effective-divisor-difference-type. -/
instance PluckerStratumPrimeEx.instGroupoid : Groupoid (PluckerStratumPrimeEx p T ω n d) :=
  inferInstanceAs (Groupoid (InducedCategory (InterpolatingQEx p T ω n (k + 1))
    PluckerStratumPrimeEx.toPluckerDataEx))

/-- The inclusion `^dQ'_{k+1,ex} → Q_{k+1,ex}`.
See more: gaitsgory-vanishing-conjecture, §4.12, unnumbered.
Catalogue: rt-def-closed-substack-dq-k-1-ex-effective-divisor-difference-type. -/
def PluckerStratumPrimeEx.toQEx :
    PluckerStratumPrimeEx p T ω n d ⥤ InterpolatingQEx p T ω n (k + 1) :=
  inducedFunctor PluckerStratumPrimeEx.toPluckerDataEx

/-- `^dQ'_k(T)` is the full subgroupoid of `^dQ_k(T)` on its points.
See more: gaitsgory-vanishing-conjecture, §5.2, unnumbered.
Catalogue: rt-def-closed-substack-dq-k. -/
instance PluckerStratumPrime.instGroupoid : Groupoid (PluckerStratumPrime p T ω n d) :=
  inferInstanceAs (Groupoid (InducedCategory (PluckerStratum p T ω n d)
    PluckerStratumPrime.toPluckerStratum))

/-- The inclusion `^dQ'_k → ^dQ_k`.
See more: gaitsgory-vanishing-conjecture, §5.2, unnumbered.
Catalogue: rt-def-closed-substack-dq-k. -/
def PluckerStratumPrime.toStratum : PluckerStratumPrime p T ω n d ⥤ PluckerStratum p T ω n d :=
  inducedFunctor PluckerStratumPrime.toPluckerStratum

/-- The map `^dQ'_k → Q_k`, `^dQ'_k ⊂ ^dQ_k → Q_k`.
See more: gaitsgory-vanishing-conjecture, §5.2, unnumbered.
Catalogue: rt-def-closed-substack-dq-k. -/
def PluckerStratumPrime.toQ : PluckerStratumPrime p T ω n d ⥤ InterpolatingQ p T ω n k :=
  PluckerStratumPrime.toStratum ⋙ PluckerStratum.toQ

variable {r s : ℕ} {b : ℤ} {hs : s ≤ k}

/-- A morphism of `TwistedMap`s: equal divisors, maps of `M'` and `N` commuting with `s`, `map`.
See more: gaitsgory-vanishing-conjecture, §4.12, unnumbered.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
@[ext]
structure TwistedMap.Hom (x y : TwistedMap p T ω r b d) where
  chain : x.chain = y.chain
  /-- On `M'`. -/ bundle : x.bundle ⟶ y.bundle
  /-- On `N`. -/ line : x.line ⟶ y.line
  sec : x.sec ≫ line = y.sec
  map : x.map ≫ bundle = line ≫ y.map

/-- `TwistedMap`s form a category; `^dP_k` is its core.
See more: gaitsgory-vanishing-conjecture, §4.12, unnumbered.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
instance TwistedMap.instCategory : Category (TwistedMap p T ω r b d) where
  Hom := TwistedMap.Hom
  id _ := ⟨rfl, 𝟙 _, 𝟙 _, Category.comp_id _, by rw [Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.chain.trans g.chain, f.bundle ≫ g.bundle, f.line ≫ g.line,
    by rw [← Category.assoc, f.sec, g.sec],
    by rw [← Category.assoc, f.map, Category.assoc, g.map, Category.assoc]⟩
  id_comp _ := TwistedMap.Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := TwistedMap.Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := TwistedMap.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- `Ω^b(D'_k) → M'` is an injective bundle map with quotient of rank `r'`: there is a short exact
sequence `0 → Ω^b(D'_k) → M' → M'' → 0`, `M''` locally free of rank `r'`.
See more: gaitsgory-vanishing-conjecture, §5.2, unnumbered.
Catalogue: rt-con-stack-dp-k-1-projection-k-1. -/
def TwistedMap.IsSubbundle (r' : ℕ) : ObjectProperty (TwistedMap p T ω r b d) := fun x ↦
  ∃ (Q : (family p T).Modules) (π : x.bundle ⟶ Q) (w : x.map ≫ π = 0),
    (ShortComplex.mk x.map π w).ShortExact ∧ IsLocallyFreeWithRank (fun _ ↦ r') Q

/-- A morphism of flag towers: equal divisors, maps of all `M/M_i`, `M_{j+1}/M_j`, `N` commuting
with the structure maps.
See more: gaitsgory-vanishing-conjecture, §4.12, unnumbered.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
@[ext]
structure FlagTower.Hom (x y : FlagTower p T ω n d s hs b) where
  chain : x.chain = y.chain
  /-- On `M/M_i`. -/ quot (i) : x.quot i ⟶ y.quot i
  /-- On `M_{j+1}/M_j`. -/ gr (j) : x.gr j ⟶ y.gr j
  /-- On `N`. -/ line : x.line ⟶ y.line
  grSec (j) : x.grSec j ≫ gr j = y.grSec j
  ι (j) : x.ι j ≫ quot j.castSucc = gr j ≫ y.ι j
  π (j) : x.π j ≫ quot j.succ = quot j.castSucc ≫ y.π j
  sec : x.sec ≫ line = y.sec
  map : x.map ≫ quot (Fin.last s) = line ≫ y.map

/-- Flag towers form a category; the flag forms of `^dQ'_{k+1,ex}`, `^dQ'_k` are cores.
See more: gaitsgory-vanishing-conjecture, §4.12, unnumbered.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
instance FlagTower.instCategory : Category (FlagTower p T ω n d s hs b) where
  Hom := FlagTower.Hom
  id _ := ⟨rfl, fun _ ↦ 𝟙 _, fun _ ↦ 𝟙 _, 𝟙 _, fun _ ↦ Category.comp_id _,
    fun _ ↦ by simp only [Category.comp_id, Category.id_comp],
    fun _ ↦ by simp only [Category.comp_id, Category.id_comp], Category.comp_id _,
    by simp only [Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.chain.trans g.chain, fun i ↦ f.quot i ≫ g.quot i, fun j ↦ f.gr j ≫ g.gr j,
    f.line ≫ g.line, fun j ↦ by rw [← Category.assoc, f.grSec j, g.grSec j],
    fun j ↦ by rw [← Category.assoc, f.ι j, Category.assoc, g.ι j, Category.assoc],
    fun j ↦ by rw [← Category.assoc, f.π j, Category.assoc, g.π j, Category.assoc],
    by rw [← Category.assoc, f.sec, g.sec],
    by rw [← Category.assoc, f.map, Category.assoc, g.map, Category.assoc]⟩
  id_comp _ := FlagTower.Hom.ext (funext fun _ ↦ Category.id_comp _)
    (funext fun _ ↦ Category.id_comp _) (Category.id_comp _)
  comp_id _ := FlagTower.Hom.ext (funext fun _ ↦ Category.comp_id _)
    (funext fun _ ↦ Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := FlagTower.Hom.ext (funext fun _ ↦ Category.assoc _ _ _)
    (funext fun _ ↦ Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The last step `(D; M/M_s, Ω^b(D'_k) → M/M_s)` of a flag tower.
See more: gaitsgory-vanishing-conjecture, §4.12, unnumbered.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
def FlagTower.tail : FlagTower p T ω n d s hs b ⥤ TwistedMap p T ω (n - s) b d where
  obj x := ⟨x.chain, x.quot (Fin.last s), x.quot_rank _, x.line, x.line_rank, x.sec, x.sec_cut,
    x.map⟩
  map f := TwistedMap.Hom.mk (FlagTower.Hom.chain f) (FlagTower.Hom.quot f _)
    (FlagTower.Hom.line f) (FlagTower.Hom.sec f) (FlagTower.Hom.map f)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (p T) in
/-- `^dP_k(T)`: `(D_1, …, D_k)` with `D'_i`, `D'_{i+1} - D'_i` effective, `M'` of rank `n - k` and
a map `Ω^{n-k-1}(D'_k) → M'`; morphisms are isomorphisms.
See more: gaitsgory-vanishing-conjecture, §4.12, unnumbered.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
abbrev StratumP (ω : X.CharacterLineBundles ℤ) (n k : ℕ) (d : Fin k → ℕ) : Type (u + 1) :=
  Core (TwistedMap p T ω (n - k) ((n : ℤ) - k - 1) d)

variable (p T) in
/-- `^dP'_{k-1}(T)`, `k ≥ 1`: `(D_1, …, D_k)` as for `^dP_k`, `M''` of rank `n - k + 1` and an
injective bundle map `κ̃_k : Ω^{n-k}(D'_k) ↪ M''` (quotient `M'` of rank `n - k`).
See more: gaitsgory-vanishing-conjecture, §5.2, unnumbered.
Catalogue: rt-con-stack-dp-k-1-projection-k-1. -/
abbrev StratumP' (ω : X.CharacterLineBundles ℤ) (n k : ℕ) (d : Fin k → ℕ) : Type (u + 1) :=
  Core (TwistedMap.IsSubbundle (p := p) (T := T) (ω := ω) (r := n - (k - 1)) (b := (n : ℤ) - k)
    (d := d) (n - k)).FullSubcategory

variable (p T) in
/-- `^dQ'_{k+1,ex}(T)` in flag form: `M_1 ⊂ ⋯ ⊂ M_k ⊂ M` with `M_i/M_{i-1} ≅ Ω^{n-i}(D'_i)` and
`κ̃'_{k+1} : Ω^{n-k-1}(D'_k) → M/M_k`.
See more: gaitsgory-vanishing-conjecture, §4.12, unnumbered.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
abbrev FlagStratumEx (ω : X.CharacterLineBundles ℤ) (n k : ℕ) (d : Fin k → ℕ) : Type (u + 1) :=
  Core (FlagTower p T ω n d k le_rfl ((n : ℤ) - k - 1))

variable (p T) in
/-- `^dQ'_k(T)` in flag form, `k ≥ 1`: `M_1 ⊂ ⋯ ⊂ M_k ⊂ M`, `M_i/M_{i-1} ≅ Ω^{n-i}(D'_i)`, the
last step `Ω^{n-k}(D'_k) ≅ M_k/M_{k-1} ↪ M/M_{k-1}` with quotient `M/M_k` of rank `n - k`.
See more: gaitsgory-vanishing-conjecture, §5.2, unnumbered.
Catalogue: rt-con-stack-dp-k-1-projection-k-1. -/
abbrev FlagStratum (ω : X.CharacterLineBundles ℤ) (n k : ℕ) (d : Fin k → ℕ) : Type (u + 1) :=
  Core (ObjectProperty.FullSubcategory
    fun x : FlagTower p T ω n d (k - 1) (Nat.sub_le k 1) ((n : ℤ) - k) ↦
      TwistedMap.IsSubbundle (n - k) (FlagTower.tail.obj x))

/-- `φ_k : ^dQ'_{k+1,ex} → ^dP_k`, `(M_•, κ̃'_{k+1}) ↦ (M/M_k, Ω^{n-k-1}(D'_k) → M/M_k)`.
See more: gaitsgory-vanishing-conjecture, §4.12, unnumbered.
Catalogue: rt-con-stack-dp-k-smooth-contractible-fiber-projection-k. -/
def StratumP.proj : FlagStratumEx p T ω n k d ⥤ StratumP p T ω n k d :=
  FlagTower.tail.core

/-- `φ'_{k-1} : ^dQ'_k → ^dP'_{k-1}`, `M_• ↦ (M/M_{k-1}, Ω^{n-k}(D'_k) ≅ M_k/M_{k-1} ↪ M/M_{k-1})`.
See more: gaitsgory-vanishing-conjecture, §5.2, unnumbered.
Catalogue: rt-con-stack-dp-k-1-projection-k-1. -/
def StratumP'.proj : FlagStratum p T ω n k d ⥤ StratumP' p T ω n k d :=
  (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ FlagTower.tail) fun x ↦ x.property).core

end AlgebraicGeometry.Drinfeld
