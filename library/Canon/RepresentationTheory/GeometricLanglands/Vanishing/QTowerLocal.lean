import Canon.RepresentationTheory.GeometricLanglands.Vanishing.QTower

noncomputable section

universe u v
open CategoryTheory Limits

/-- A full subcategory of a groupoid is a groupoid.
See more: gaitsgory-vanishing-conjecture, §4.2, unnumbered.
Catalogue: rt-def-open-substack-q-k-y-induced-flag-formal-disk. -/
instance CategoryTheory.ObjectProperty.FullSubcategory.instGroupoid {C : Type u} [Groupoid.{v} C]
    (P : ObjectProperty C) : Groupoid P.FullSubcategory :=
  inferInstanceAs (Groupoid (InducedCategory C ObjectProperty.FullSubcategory.obj))

namespace AlgebraicGeometry.Drinfeld

open Laumon

/-- `κ : Λ^i E → N` does not vanish along `s : Z → Y`: near each `s(z)` it is onto `N`.
See more: gaitsgory-vanishing-conjecture, §4.2, unnumbered.
Catalogue: rt-def-open-substack-q-k-y-induced-flag-formal-disk. -/
def _root_.AlgebraicGeometry.Scheme.Modules.AlternatingHom.IsNonvanishingAt {Y Z : Scheme.{u}}
    {E N : Y.Modules} {i : ℕ} (κ : E.AlternatingHom N i) (s : Z ⟶ Y) : Prop :=
  ∀ z, ∃ U : Y.Opens, s z ∈ U ∧ ∀ V ≤ U, IsAffineOpen V →
    Submodule.span Γ(Y, V) (Set.range (κ.app V)) = ⊤

/-- `κ ∘ Λ^i π : Λ^i E' → N`, the pullback of `κ : Λ^i E → N` along `π : E' → E`.
See more: gaitsgory-vanishing-conjecture, §6.2, unnumbered (p. 40, prose).
Catalogue: rt-def-stack-fl-q-n1-n2-k-maps-q-n1-n2-k-p-n1-n2-k. -/
def _root_.AlgebraicGeometry.Scheme.Modules.AlternatingHom.compHom {Y : Scheme.{u}}
    {E E' N : Y.Modules} {i : ℕ} (κ : E.AlternatingHom N i) (π : E' ⟶ E) :
    E'.AlternatingHom N i where
  app U := (κ.app U).compLinearMap
    { toFun := π.app U, map_add' := map_add _, map_smul' := Scheme.Modules.Hom.app_smul π }
  naturality {U V} h v := by
    rw [AlternatingMap.compLinearMap_apply, AlternatingMap.compLinearMap_apply, ← κ.naturality h]
    exact congrArg (κ.app V) (funext fun j ↦
      congrArg (fun g ↦ g (v j)) (π.mapPresheaf.naturality (homOfLE h).op))

variable {X S : Scheme.{u}} (p : X ⟶ S) (T : Over S) (ω : X.CharacterLineBundles ℤ)
  (y : Over.mk (𝟙 S) ⟶ Over.mk p)

/-- `y_T : T → X_T`, the graph of the constant family `T → S → X` at an `S`-point `y` of `X`.
See more: gaitsgory-vanishing-conjecture, §4.2, unnumbered.
Catalogue: rt-def-open-substack-q-k-y-induced-flag-formal-disk. -/
def constGraph : T.left ⟶ family p T :=
  graph p T (Over.homMk T.hom ≫ y)

variable {p T} {L : ℕ → (family p T).Modules} {n k : ℕ}

/-- None of `κ_1, …, κ_k` vanishes at `y`: the condition cutting out `Q_k^y ⊂ Q_k`.
See more: gaitsgory-vanishing-conjecture, §4.2, unnumbered.
Catalogue: rt-def-open-substack-q-k-y-induced-flag-formal-disk. -/
def PluckerData.Avoids (q : PluckerData p T L n k) : Prop :=
  ∀ i hi hk, (q.kappa i hi hk).IsNonvanishingAt (constGraph p T y)

variable (p T)

/-- `Q_k^y(T)`: the points of `Q_k(T)` none of whose `κ_i` vanishes at `y`.
See more: gaitsgory-vanishing-conjecture, §4.2, unnumbered.
Catalogue: rt-def-open-substack-q-k-y-induced-flag-formal-disk. -/
abbrev InterpolatingQAt (n k : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun q : InterpolatingQ p T ω n k ↦ q.Avoids y

/-- `Q^y_{k+1,ex}(T)`, the preimage of `Q_k^y` in `Q_{k+1,ex}`: `κ_1, …, κ_k` do not vanish at `y`.
See more: gaitsgory-vanishing-conjecture, §4.10, unnumbered.
Catalogue: rt-def-y-avoiding-stratum-dq-k-y-extension-dq-y-k-1-ex. -/
abbrev InterpolatingQExAt (n k : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun q : InterpolatingQEx p T ω n (k + 1) ↦
    (PluckerDataEx.forget.obj q).Avoids y

/-- `^dQ_k^y(T) = ^dQ_k(T) ∩ Q_k^y(T)`.
See more: gaitsgory-vanishing-conjecture, §4.10, unnumbered.
Catalogue: rt-def-y-avoiding-stratum-dq-k-y-extension-dq-y-k-1-ex. -/
abbrev PluckerStratumAt (n : ℕ) {k : ℕ} (d : Fin k → ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun x : PluckerStratum p T ω n d ↦ x.Avoids y

/-- `^dQ^y_{k+1,ex}(T)`: the points of `Q_{k+1,ex}(T)` over `^dQ_k^y(T)` (the `D_i` are determined).
See more: gaitsgory-vanishing-conjecture, §4.10, unnumbered.
Catalogue: rt-def-y-avoiding-stratum-dq-k-y-extension-dq-y-k-1-ex. -/
abbrev PluckerStratumExAt (n : ℕ) {k : ℕ} (d : Fin k → ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun q : InterpolatingQEx p T ω n (k + 1) ↦
    ∃ x : PluckerStratumAt p T ω y n d, x.obj.toPluckerData = PluckerDataEx.forget.obj q

/-- `^dP_k^y(T) ⊂ ^dP_k(T)`: the points whose divisors `D_i` avoid `y`.
See more: gaitsgory-vanishing-conjecture, §4.12, unnumbered.
Catalogue: rt-def-y-avoiding-open-substacks-dp-k-y-dq-y-k-1-ex. -/
abbrev StratumPAt (n k : ℕ) (d : Fin k → ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun x : StratumP p T ω n k d ↦
    ∀ j t, constGraph p T y t ∉ (x.of.chain.div j).support

/-- `^dQ^y_{k+1,ex}'(T) = ^dQ'_{k+1,ex}(T) ∩ Q^y_{k+1,ex}(T)`, in Plücker form.
See more: gaitsgory-vanishing-conjecture, §4.12, unnumbered.
Catalogue: rt-def-y-avoiding-open-substacks-dp-k-y-dq-y-k-1-ex. -/
abbrev PluckerStratumPrimeExAt (n : ℕ) {k : ℕ} (d : Fin k → ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun x : PluckerStratumPrimeEx p T ω n d ↦
    (PluckerDataEx.forget.obj x.toPluckerDataEx).Avoids y

/-- `Q^y_k(T) = ∩_j Q^{y_j}_k(T)` for pairwise distinct (disjoint) points `y_1, …, y_m` of `X`.
See more: gaitsgory-vanishing-conjecture, §4.6, unnumbered.
Catalogue: rt-def-multi-point-open-substack-q-y-k-product-groupoid-hn-y-k-y-fi. -/
abbrev InterpolatingQAtPoints {m : ℕ} (y : Fin m → (Over.mk (𝟙 S) ⟶ Over.mk p))
    (_ : Pairwise fun j l ↦ Disjoint (Set.range (y j).left) (Set.range (y l).left)) (n k : ℕ) :=
  ObjectProperty.FullSubcategory fun q : InterpolatingQ p T ω n k ↦ ∀ j, q.Avoids (y j)

/-- `Q_{n_1,k}(T)`: `M_1 ∈ Bun_{n_1}`, `κ_{n_1,i} : Ω^{(n-1)+⋯+(n-i)} → Λ^i M_1` (`i ≤ k`), Plücker.
See more: gaitsgory-vanishing-conjecture, §6.2, unnumbered (p. 40, prose).
Catalogue: rt-def-stack-q-n1-k-partial-pl-cker-data-bun-n1. -/
abbrev PartialQ (n n₁ k : ℕ) : Type (u + 1) :=
  PluckerData p T (fun i ↦ family.const p T (ω.line (-(pluckerDegree n i : ℤ)))) n₁ k

/-- `Fl^Q_{n_1,n_2,k}(T)`: `0 → M_1 → M → M_2 → 0` (ranks `n_1, n_2`, `n = n_1 + n_2`) and Plücker
data `κ_i : Ω^{(n-1)+⋯+(n-i)} → Λ^i M_1`, dually `0 → M_2^* → M^* → M_1^* → 0`, onto on affines.
See more: gaitsgory-vanishing-conjecture, §6.2, unnumbered (p. 40, prose).
Catalogue: rt-def-stack-fl-q-n1-n2-k-maps-q-n1-n2-k-p-n1-n2-k. -/
structure FlagQ (n₁ n₂ k : ℕ) : Type (u + 1) where
  /-- `(M_1^*, κ_i^*)`. -/ first : PartialQ p T ω (n₁ + n₂) n₁ k
  /-- `M_2^* ∈ Bun_{n_2}`. -/ second : InterpolatingQ p T ω n₂ 0
  /-- `M^*`. -/ dual : (family p T).Modules
  dual_rank : IsLocallyFreeWithRank (fun _ ↦ n₁ + n₂) dual
  /-- `M_2^* ↪ M^*`. -/ ι : second.dual ⟶ dual
  /-- `M^* ↠ M_1^*`. -/ π : dual ⟶ first.dual
  zero : ι ≫ π = 0
  exact : (ShortComplex.mk ι π zero).ShortExact
  surj (V : (family p T).Opens) : IsAffineOpen V → Function.Surjective (π.app V)

variable {p T ω} {n₁ n₂ : ℕ}

/-- An isomorphism of points of `Fl^Q`: of `(M_1^*, κ)`, `M_2^*`, `M^*`, commuting with `ι`, `π`.
See more: gaitsgory-vanishing-conjecture, §6.2, unnumbered (p. 40, prose).
Catalogue: rt-def-stack-fl-q-n1-n2-k-maps-q-n1-n2-k-p-n1-n2-k. -/
@[ext]
structure FlagQ.Hom (x y : FlagQ p T ω n₁ n₂ k) where
  /-- On `(M_1^*, κ)`. -/ first : x.first ⟶ y.first
  /-- On `M_2^*`. -/ second : x.second ⟶ y.second
  /-- On `M^*`. -/ iso : x.dual ≅ y.dual
  ι : x.ι ≫ iso.hom = (PluckerData.Hom.iso second).hom ≫ y.ι
  π : x.π ≫ (PluckerData.Hom.iso first).hom = iso.hom ≫ y.π

/-- `Fl^Q_{n_1,n_2,k}(T)` is a groupoid.
See more: gaitsgory-vanishing-conjecture, §6.2, unnumbered (p. 40, prose).
Catalogue: rt-def-stack-fl-q-n1-n2-k-maps-q-n1-n2-k-p-n1-n2-k. -/
instance FlagQ.instGroupoid : Groupoid (FlagQ p T ω n₁ n₂ k) where
  Hom := FlagQ.Hom
  id x := ⟨𝟙 _, 𝟙 _, Iso.refl _,
    show x.ι ≫ 𝟙 _ = 𝟙 _ ≫ x.ι by simp only [Category.comp_id, Category.id_comp],
    show x.π ≫ 𝟙 _ = 𝟙 _ ≫ x.π by simp only [Category.comp_id, Category.id_comp]⟩
  comp {x _ z} f g := ⟨f.first ≫ g.first, f.second ≫ g.second, f.iso ≪≫ g.iso,
    show x.ι ≫ f.iso.hom ≫ g.iso.hom = ((PluckerData.Hom.iso f.second).hom ≫
        (PluckerData.Hom.iso g.second).hom) ≫ z.ι by
      rw [← Category.assoc, f.ι, Category.assoc, g.ι, Category.assoc],
    show x.π ≫ (PluckerData.Hom.iso f.first).hom ≫ (PluckerData.Hom.iso g.first).hom =
        (f.iso.hom ≫ g.iso.hom) ≫ z.π by
      rw [← Category.assoc, f.π, Category.assoc, g.π, Category.assoc]⟩
  inv f := ⟨Groupoid.inv f.first, Groupoid.inv f.second, f.iso.symm,
    show _ ≫ f.iso.inv = (PluckerData.Hom.iso f.second).inv ≫ _ by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← f.ι]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id],
    show _ ≫ (PluckerData.Hom.iso f.first).inv = f.iso.inv ≫ _ by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← f.π]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  id_comp f := FlagQ.Hom.ext (Category.id_comp _) (Category.id_comp _) (Iso.refl_trans _)
  comp_id f := FlagQ.Hom.ext (Category.comp_id _) (Category.comp_id _) (Iso.trans_refl _)
  assoc _ _ _ :=
    FlagQ.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Iso.trans_assoc _ _ _)
  inv_comp f := FlagQ.Hom.ext (Groupoid.inv_comp _) (Groupoid.inv_comp _) (Iso.symm_self_id _)
  comp_inv f := FlagQ.Hom.ext (Groupoid.comp_inv _) (Groupoid.comp_inv _) (Iso.self_symm_id _)

/-- `q_{n_1,n_2,k} : Fl^Q_{n_1,n_2,k} → Q_{n_1,k} × Bun_{n_2}`, forgetting `M`.
See more: gaitsgory-vanishing-conjecture, §6.2, unnumbered (p. 40, prose).
Catalogue: rt-def-stack-fl-q-n1-n2-k-maps-q-n1-n2-k-p-n1-n2-k. -/
def FlagQ.toProd :
    FlagQ p T ω n₁ n₂ k ⥤ PartialQ p T ω (n₁ + n₂) n₁ k × InterpolatingQ p T ω n₂ 0 where
  obj x := (x.first, x.second)
  map f := (FlagQ.Hom.first f, FlagQ.Hom.second f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `p_{n_1,n_2,k} : Fl^Q_{n_1,n_2,k} → Q_k`, `κ_i ↦ (Ω^⋯ → Λ^i M_1 → Λ^i M)`: `κ_i^* ∘ Λ^i π`.
See more: gaitsgory-vanishing-conjecture, §6.2, unnumbered (p. 40, prose).
Catalogue: rt-def-stack-fl-q-n1-n2-k-maps-q-n1-n2-k-p-n1-n2-k. -/
def FlagQ.toQ : FlagQ p T ω n₁ n₂ k ⥤ InterpolatingQ p T ω (n₁ + n₂) k where
  obj x := ⟨x.dual, x.dual_rank, fun i hi hk ↦ (x.first.kappa i hi hk).compHom x.π,
    fun i hi hk ↦ by
      intro t
      obtain ⟨z, hz, U, hU, h⟩ := x.first.nonzero i hi hk t
      exact ⟨z, hz, U, hU, fun V hV hA ↦ (congrArg (Submodule.span Γ(family p T, V))
        ((x.surj V hA).comp_left.range_comp _)).trans (h V hV hA)⟩,
    fun V hV ↦ by
      intro a b hb hba ha m hm hm0 v w
      simpa only [Scheme.Modules.AlternatingHom.compHom, AlternatingMap.compLinearMap_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Function.comp_def, Function.apply_extend] using
        x.first.plucker V hV a b hb hba ha m hm hm0 (fun j ↦ x.π.app V (v j))
          (fun j ↦ x.π.app V (w j))⟩
  map {x y} f := PluckerData.Hom.mk (FlagQ.Hom.iso f) fun i hi hk U v ↦ by
    have h : (fun j ↦ y.π.app U ((FlagQ.Hom.iso f).hom.app U (v j))) =
        fun j ↦ (PluckerData.Hom.iso (FlagQ.Hom.first f)).hom.app U (x.π.app U (v j)) :=
      funext fun j ↦ (congrArg (fun g ↦ Scheme.Modules.Hom.app g U (v j)) (FlagQ.Hom.π f)).symm
    exact (congrArg ((y.first.kappa i hi hk).app U) h).trans
      (PluckerData.Hom.comm (FlagQ.Hom.first f) i hi hk U _)
  map_id _ := rfl
  map_comp _ _ := rfl

end AlgebraicGeometry.Drinfeld
