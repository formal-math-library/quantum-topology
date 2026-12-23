/-
The skein category for `SU(N)` divided by its negligible morphisms, without coupons.
-/
import Canon.Homfly.SkeinCategory
import Canon.Homfly.YoungIdempotent
import Canon.Lemmas.CategoryTheory.KaroubiRibbon
import Canon.Lemmas.Homfly.SkeinCategory.TangleFunctor
import Canon.Lemmas.SkeinStructure.NegligibleSkein.ColumnIdempotent
import Canon.Lemmas.TensorCat.FullSubcategory
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.QuantumGroup.QNumber
import Canon.TensorCat.IdempotentCompletion
import Canon.TensorCat.RestrictTwist
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Blanchet's category `H^{(N,K,a)}`

The framed HOMFLY-PT skein category at `v = s⁻ᴺ` is completed by the Young idempotents of the
diagrams `λ` with `λ₁ + λ₁^∨ ≤ N + K` and divided by its negligible morphisms.  It is built as a
full subcategory: all idempotents are adjoined, the negligible morphisms are divided out, and the
objects kept are those made from the labelled points by tensor products and duals.  The category
`H^{N,K}` (`Homfly.SUNSkeinCategory`) has, in addition, coupons which make the column with `N`
cells the unit object; here that column is an object of its own.

* `SkeinStructure.NegligibleSkeinCategory k N K a s`: the category, with its braiding, its duals
  and its twist.
* `SkeinStructure.NegligibleSkeinCategory.column`: the object `1^N`.
-/

open CategoryTheory MonoidalCategory

universe w

noncomputable section

namespace SkeinStructure

variable (k : Type w) [Field k] (N : ℕ) (a s : kˣ)

/-- The framed HOMFLY-PT skein category at `v = s⁻ᴺ`. -/
abbrev baseSkein : LinearMonoidalCat.{w, w, 0} k :=
  Homfly.SkeinCategory k a (s ^ N)⁻¹ ((s : k) - (↑s⁻¹ : k)) (QuantumGroup.qInt s N)

/-- A sign word as an object of the skein category at `v = s⁻ᴺ`. -/
abbrev word (u : List Bool) : baseSkein k N a s :=
  Homfly.SkeinCategory.obj a _ _ _ u

/-- The idempotent completion of the framed HOMFLY-PT skein category at `v = s⁻ᴺ`. -/
abbrev completedSkein : LinearMonoidalCat.{w, w, w} k :=
  TensorCat.idempotentCompletion (baseSkein k N a s)

/-- The twist of the completed skein category. -/
abbrev completedTwist : 𝟭 (completedSkein k N a s) ≅ 𝟭 (completedSkein k N a s) :=
  TensorCat.karoubiTwist (Homfly.SkeinCategory.twist a _ _ _)

/-- The twist of the completed skein category is a ribbon structure. -/
theorem isRibbon_completedTwist : TensorCat.IsRibbon (completedTwist k N a s) :=
  Idempotents.Karoubi.isRibbon_natIsoId (Homfly.SkeinCategory.isRibbon_skeinTwist _ _ _ _)

/-- The negligible morphisms of the completed skein category are the members of a tensor ideal,
as the category is spherical. -/
theorem mem_negligible_iff {P Q : completedSkein k N a s} (f : P ⟶ Q) :
    f ∈ (@TensorIdeal.negligible k _ (completedSkein k N a s) _ _ _ _ _ _ _
        (TensorCat.twistPivotal _ (isRibbon_completedTwist k N a s).1)).hom P Q ↔
      ∀ g : Q ⟶ P, TensorCat.ribbonTrace (completedTwist k N a s) (f ≫ g) = 0 := by
  have h := isRibbon_completedTwist k N a s
  let _ := TensorCat.twistPivotal _ h.1
  have := TensorCat.isSpherical_twistPivotal h
  refine (TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero f).trans ?_
  exact forall_congr' fun g => by rw [h.ribbonTrace_eq_leftTrace_twistPivotal]

/-- The tensor ideal of the negligible morphisms: those `f` for which the quantum trace of
`f ≫ g` is zero for every `g` in the opposite direction. -/
def negligibleSkeinIdeal : TensorIdeal k (completedSkein k N a s) where
  hom P Q :=
    { carrier := {f | ∀ g : Q ⟶ P, TensorCat.ribbonTrace (completedTwist k N a s) (f ≫ g) = 0}
      add_mem' := fun hf hg => (mem_negligible_iff k N a s _).1 (Submodule.add_mem _
        ((mem_negligible_iff k N a s _).2 hf) ((mem_negligible_iff k N a s _).2 hg))
      zero_mem' := (mem_negligible_iff k N a s _).1 (Submodule.zero_mem _)
      smul_mem' := fun c _ hf => (mem_negligible_iff k N a s _).1
        (Submodule.smul_mem _ c ((mem_negligible_iff k N a s _).2 hf)) }
  comp_mem hα β γ :=
    ⟨(mem_negligible_iff k N a s _).1
        ((TensorIdeal.comp_mem _ ((mem_negligible_iff k N a s _).2 hα) β γ).1),
      (mem_negligible_iff k N a s _).1
        ((TensorIdeal.comp_mem _ ((mem_negligible_iff k N a s _).2 hα) β γ).2)⟩
  tensor_mem hα β :=
    ⟨(mem_negligible_iff k N a s _).1
        ((TensorIdeal.tensor_mem _ ((mem_negligible_iff k N a s _).2 hα) β).1),
      (mem_negligible_iff k N a s _).1
        ((TensorIdeal.tensor_mem _ ((mem_negligible_iff k N a s _).2 hα) β).2)⟩

/-- The completion by all idempotents with the negligible morphisms divided out: the morphisms
of `H^{(N,K,a)}` are read in it. -/
def purifiedSkein : LinearMonoidalCat.{w, w, w} k :=
  (negligibleSkeinIdeal k N a s).Quotient

/-- The braiding of the purified category, inherited from the tangles. -/
instance purifiedBraided : BraidedCategory (purifiedSkein k N a s) :=
  inferInstanceAs (BraidedCategory (negligibleSkeinIdeal k N a s).Quotient)

/-- The duals of the purified category, inherited from the tangles. -/
instance purifiedRightRigid : RightRigidCategory (purifiedSkein k N a s) :=
  (negligibleSkeinIdeal k N a s).quotientRightRigid

/-- The twist of the purified category: the class of the twist of tangles cut down by
idempotents. -/
def purifiedTwist : 𝟭 (purifiedSkein k N a s) ≅ 𝟭 (purifiedSkein k N a s) :=
  TensorIdeal.Quotient.natIsoId (negligibleSkeinIdeal k N a s) (completedTwist k N a s)

/-- The functor which takes a morphism of the completed skein category to its class. -/
def proj : completedSkein k N a s ⥤ purifiedSkein k N a s :=
  (negligibleSkeinIdeal k N a s).quotientFunctor

open Classical in
/-- The object cut out of `X` by `y` where `y` is idempotent, and by zero elsewhere. -/
def idempotentImage (X : baseSkein k N a s) (y : X ⟶ X) : purifiedSkein k N a s :=
  (proj k N a s).obj
    (if h : y ≫ y = y then TensorCat.idempotentCompletion.mk X y h
      else TensorCat.idempotentCompletion.mk X 0 Limits.zero_comp)

/-- A point labelled by a Young diagram `μ`: the row of one upward point for each cell, cut down
by the Young idempotent `y_μ`. -/
def youngImage (μ : YoungDiagram) : purifiedSkein k N a s :=
  idempotentImage k N a s (BraidRep.tensorPow (word k N a s [false]) μ.cells.card)
    (Homfly.youngMorphism a s (word k N a s [false]) μ)

/-- The row of `n` upward points cut down by the quantum antisymmetriser `g_n`. -/
def antisymmetriserImage (n : ℕ) : purifiedSkein k N a s :=
  idempotentImage k N a s (BraidRep.tensorPow (word k N a s [false]) n)
    (Homfly.antisymmetriser a s (word k N a s [false]) n)

/-- A point labelled by a column is cut down by the antisymmetriser. -/
theorem youngImage_of_column {μ : YoungDiagram} (hμ : μ.colLen 1 = 0) :
    youngImage k N a s μ = antisymmetriserImage k N a s μ.cells.card := by
  exact congrArg (idempotentImage k N a s _)
    (Homfly.youngMorphism_of_column a s (word k N a s [false]) hμ)

/-- The set `C_{N,K}` of the diagrams whose first row and first column have together at most
`N + K` cells; at the parameters of the source their Young idempotents exist. -/
def levelDiagrams (K : ℕ) : Set YoungDiagram :=
  {μ | μ.rowLen 0 + μ.colLen 0 ≤ N + K}

/-- An oriented point with a label, upward for `false` and downward for `true`. -/
def label (p : YoungDiagram × Bool) : purifiedSkein k N a s :=
  if p.2 then (youngImage k N a s p.1)ᘁ else youngImage k N a s p.1

/-- A row of oriented labelled points. -/
def row : List (YoungDiagram × Bool) → purifiedSkein k N a s
  | [] => 𝟙_ _
  | p :: l => label k N a s p ⊗ row l

/-- A row followed by a row is their tensor product. -/
theorem nonempty_row_append_iso : ∀ l m : List (YoungDiagram × Bool),
    Nonempty (row k N a s (l ++ m) ≅ (row k N a s l ⊗ row k N a s m : purifiedSkein k N a s))
  | [], m => ⟨(λ_ _).symm⟩
  | p :: l, m => by
    obtain ⟨e⟩ := nonempty_row_append_iso l m
    exact ⟨whiskerLeftIso _ e ≪≫ (α_ _ _ _).symm⟩

/-- The dual of a row is the reversed row with the orientations reversed. -/
theorem nonempty_row_dual_iso : ∀ l : List (YoungDiagram × Bool),
    Nonempty (((row k N a s l)ᘁ : purifiedSkein k N a s) ≅
      row k N a s (l.reverse.map fun p => (p.1, !p.2)))
  | [] => ⟨rightDualIso (RightRigidCategory.rightDual (C := purifiedSkein k N a s) (𝟙_ _)).exact
      exactPairingUnit⟩
  | p :: l => by
    obtain ⟨e⟩ := nonempty_row_dual_iso l
    obtain ⟨e'⟩ := nonempty_row_append_iso k N a s
      (l.reverse.map fun p => (p.1, !p.2)) [(p.1, !p.2)]
    have hp : Nonempty (((label k N a s p)ᘁ : purifiedSkein k N a s) ≅
        label k N a s (p.1, !p.2)) := by
      obtain ⟨μ, b⟩ := p
      cases b
      · exact ⟨Iso.refl _⟩
      · exact ⟨rightDualIso
          (HasRightDual.exact (X := ((youngImage k N a s μ)ᘁ : purifiedSkein k N a s)))
          (BraidedCategory.exactPairing_swap (youngImage k N a s μ)
            ((youngImage k N a s μ)ᘁ : purifiedSkein k N a s))⟩
    obtain ⟨d⟩ := hp
    rw [List.reverse_cons, List.map_append, List.map_singleton]
    exact ⟨rightDualTensorIso _ _ ≪≫ (e ⊗ᵢ (d ≪≫ (ρ_ _).symm)) ≪≫ e'.symm⟩

/-- Isomorphic objects have isomorphic duals. -/
def dualIso {X Y : purifiedSkein k N a s} (e : X ≅ Y) :
    (Xᘁ : purifiedSkein k N a s) ≅ Yᘁ where
  hom := rightAdjointMate e.inv
  inv := rightAdjointMate e.hom
  hom_inv_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]

/-- The objects of the `C_{N,K}`-completed category, up to isomorphism: the rows of oriented
points labelled by diagrams of `C_{N,K}`. -/
def labelledObjects (K : ℕ) : ObjectProperty (purifiedSkein k N a s) := fun X =>
  ∃ l : List (YoungDiagram × Bool), (∀ p ∈ l, p.1 ∈ levelDiagrams N K) ∧
    Nonempty (X ≅ row k N a s l)

/-- A point labelled by a diagram of `C_{N,K}` is an object. -/
theorem labelledObjects_youngImage {K : ℕ} {μ : YoungDiagram} (hμ : μ ∈ levelDiagrams N K) :
    labelledObjects k N a s K (youngImage k N a s μ) :=
  ⟨[(μ, false)], by simpa using hμ, ⟨(ρ_ _).symm⟩⟩

/-- The labelled objects are closed under isomorphism. -/
theorem labelledObjects_of_iso {K : ℕ} {X Y : purifiedSkein k N a s}
    (h : labelledObjects k N a s K X) (e : X ≅ Y) : labelledObjects k N a s K Y := by
  obtain ⟨l, hl, ⟨f⟩⟩ := h
  exact ⟨l, hl, ⟨e.symm ≪≫ f⟩⟩

/-- The labelled objects are closed under duals. -/
theorem labelledObjects_dual {K : ℕ} {X : purifiedSkein k N a s}
    (h : labelledObjects k N a s K X) :
    labelledObjects k N a s K (Xᘁ : purifiedSkein k N a s) := by
  obtain ⟨l, hl, ⟨e⟩⟩ := h
  obtain ⟨f⟩ := nonempty_row_dual_iso k N a s l
  refine ⟨_, ?_, ⟨dualIso k N a s e ≪≫ f⟩⟩
  simp only [List.mem_map, List.mem_reverse]
  rintro _ ⟨p, hp, rfl⟩
  exact hl p hp

/-- The labelled objects are closed under tensor products and contain the unit object. -/
instance labelledObjects_isMonoidal (K : ℕ) : (labelledObjects k N a s K).IsMonoidal where
  prop_unit := ⟨[], by simp, ⟨Iso.refl _⟩⟩
  prop_tensor X Y h₁ h₂ := by
    obtain ⟨l, hl, ⟨e⟩⟩ := h₁
    obtain ⟨m, hm, ⟨e'⟩⟩ := h₂
    obtain ⟨f⟩ := nonempty_row_append_iso k N a s l m
    exact ⟨l ++ m, fun p hp => (List.mem_append.1 hp).elim (hl p) (hm p),
      ⟨(e ⊗ᵢ e') ≪≫ f.symm⟩⟩

/-- The column with `N` cells lies in `C_{N,K}` for `K ≥ 1`, so it labels an object. -/
theorem labelledObjects_antisymmetriserImage {K : ℕ} (hK : 1 ≤ K) :
    labelledObjects k N a s K (antisymmetriserImage k N a s N) := by
  have hs : (List.replicate N 1).SortedGE :=
    List.sortedGE_iff_pairwise.2 (List.pairwise_replicate.2 (Or.inr le_rfl))
  obtain ⟨h1, h2⟩ := NegligibleSkein.column_replicate N hs
  have h := youngImage_of_column k N a s h1
  rw [h2] at h
  rw [← h]
  refine labelledObjects_youngImage k N a s ?_
  have hr : (YoungDiagram.ofRowLens (List.replicate N 1) hs).rowLen 0 ≤ 1 := by
    by_contra hlt
    have hm := YoungDiagram.mem_iff_lt_rowLen.2 (not_le.1 hlt)
    rw [YoungDiagram.mem_iff_lt_colLen, h1] at hm
    omega
  have hc : (YoungDiagram.ofRowLens (List.replicate N 1) hs).colLen 0 ≤ N := by
    have hh := Homfly.cells_of_column h1
    have := congrArg Finset.card hh
    rw [Finset.card_image_of_injective _ fun a b h => by simpa using h, Finset.card_range] at this
    omega
  simp only [levelDiagrams, Set.mem_ofPred_eq]
  omega

/-- Blanchet's category `H^{(N,K,a)}` over the field `k`, of rank `N` and level `K`: the
`C_{N,K}`-completed framed HOMFLY-PT skein category with parameters `a`, `v = s⁻ᴺ` and `s` (so
with the circle `[N]`), purified.  An object is a row of points, each with an orientation and a
label `λ` with `λ₁ + λ₁^∨ ≤ N + K`; a morphism is a combination of tangles cut down by the Young
idempotents of the labels, taken modulo the negligible ones, those `f` for which the quantum trace
of `f ≫ g` is zero for every `g` in the opposite direction.  It is realised as a full subcategory
of the purified completion by all idempotents, so with the same morphisms.  No coupon is added:
the column with `N` cells is not identified with the unit object.

Convention: objects are taken up to isomorphism, the full subcategory of those isomorphic to a labelled row, an equivalent category; a and s are free units, at the source s is a primitive 2(N+K)-th root of unity; where a Young idempotent does not exist, the zero idempotent stands for it.

See more: blanchet-hecke-algebras-modular p.10
See more: blanchet-hecke-algebras-modular p.11
See more: blanchet-hecke-algebras-modular p.9 -/
def NegligibleSkeinCategory (K : ℕ) : LinearMonoidalCat.{w, w, w} k where
  carrier := (labelledObjects k N a s K).FullSubcategory

namespace NegligibleSkeinCategory

variable {k N} {K : ℕ}

/-- The braiding: the class of the braiding of tangles cut down by idempotents. -/
instance braidedCategory : BraidedCategory (NegligibleSkeinCategory k N a s K) :=
  inferInstanceAs (BraidedCategory (labelledObjects k N a s K).FullSubcategory)

/-- The duals, inherited from the tangles. -/
instance rightRigidCategory : RightRigidCategory (NegligibleSkeinCategory k N a s K) :=
  (labelledObjects k N a s K).rightRigidFullSubcategory fun _ h => labelledObjects_dual k N a s h

/-- The inclusion in the purified completion by all idempotents. -/
def forget : NegligibleSkeinCategory k N a s K ⥤ purifiedSkein k N a s :=
  (labelledObjects k N a s K).ι

/-- The twist: the class of the twist of tangles cut down by idempotents, so that the framing
coefficient of an object is that of the full turn of its band.

See more: blanchet-hecke-algebras-modular p.4
See more: blanchet-hecke-algebras-modular p.9
See more: blanchet-hecke-algebras-modular p.11 -/
def twist : 𝟭 (NegligibleSkeinCategory k N a s K) ≅ 𝟭 (NegligibleSkeinCategory k N a s K) :=
  TensorCat.restrictTwist (labelledObjects k N a s K) (purifiedTwist k N a s)

/-- The object `1^N` of `H^{(N,K,a)}`, the column with `N` cells: the row of `N` upward points
cut down by the quantum antisymmetriser `g_N`, which is the Young idempotent of that diagram.
The diagram lies in `C_{N,K}` as `K ≥ 1`.

Convention: where `g_N` is not idempotent, outside the source's domain, the zero idempotent is taken.

See more: blanchet-hecke-algebras-modular p.11 -/
def column (hK : 1 ≤ K) : NegligibleSkeinCategory k N a s K :=
  ⟨antisymmetriserImage k N a s N, labelledObjects_antisymmetriserImage k N a s hK⟩

end NegligibleSkeinCategory

end SkeinStructure

end
