/-
Families of twists that satisfy no relations but those of the presentation.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.Basic
import Canon.Surface.Wajnryb.Proofs.Algebra.BraidIdentities
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Complete families

A family `a` of elements is complete in genus `g` if each word that it sends to one is sent to
one by every family with the relations of the presentation of that genus. This is the form in
which the theorem goes from one genus to the next; for a family that has the relations it says
that every map onto it from a group with the relations is injective.

## Main definitions

* `Surface.Wajnryb.GenusTwoRelations`: the relations of genus two.
* `Surface.Wajnryb.HasRelations`: the relations of genus `g`.
* `Surface.Wajnryb.IsComplete`: completeness.

## Main results

* `Surface.Wajnryb.IsComplete.injective`, `Surface.Wajnryb.isComplete_of_injective`
-/

namespace Surface.Wajnryb

/-- The relations of genus two on the chain `x 1, x 2, x 3, x 4, x 0`. -/
structure GenusTwoRelations {G : Type*} [Group G] (x : ℕ → G) : Prop where
  /-- The five elements are a braid family. -/
  braidFive : IsBraidFive ![x 1, x 2, x 3, x 4, x 0]
  /-- The relation of the chain. -/
  chain : (x 1 * x 2 * x 3 * x 4 * x 0) ^ 6 = 1
  /-- The word of the involution has square one. -/
  hyper_sq : (x 1 * x 2 * x 3 * x 4 * x 0 * x 0 * x 4 * x 3 * x 2 * x 1) ^ 2 = 1
  /-- It commutes with the first twist. -/
  commute_hyper : Commute (x 1 * x 2 * x 3 * x 4 * x 0 * x 0 * x 4 * x 3 * x 2 * x 1) (x 1)

/-- The relations of the presentation in genus `g ≥ 2`. -/
def HasRelations {G : Type*} [Group G] (g : ℕ) (x : ℕ → G) : Prop :=
  if g = 2 then GenusTwoRelations x else Relations g x

/-- Every word that `a` sends to one is sent to one by all families with the relations. -/
def IsComplete {M : Type*} [Group M] (g : ℕ) (a : ℕ → M) : Prop :=
  ∀ {Q : Type} [Group Q] (y : ℕ → Q), HasRelations g y → ∀ u : FreeGroup (Fin (2 * g + 1)),
    FreeGroup.lift (fun i : Fin (2 * g + 1) => a i) u = 1 →
      FreeGroup.lift (fun i : Fin (2 * g + 1) => y i) u = 1

variable {g : ℕ}

/-- In genus three and more the relations are those of Wajnryb. -/
theorem hasRelations_iff {M : Type*} [Group M] {x : ℕ → M} (hg : 3 ≤ g) :
    HasRelations g x ↔ Relations g x := by
  rw [HasRelations, if_neg (by omega)]

/-- Relations that hold for the images under an injective homomorphism hold. -/
theorem Relations.of_injective {G H : Type*} [Group G] [Group H] {x : ℕ → G} (f : G →* H)
    (hf : Function.Injective f) (R : Relations g fun i => f (x i)) : Relations g x where
  three_le := R.three_le
  braid i hi hi' := hf (by simpa only [map_mul] using R.braid i hi hi')
  comm i j hi hij hj := hf (by simpa only [map_mul] using (R.comm i j hi hij hj).eq)
  braid_zero := hf (by simpa only [map_mul] using R.braid_zero)
  comm_zero i hi hi4 hig := hf (by simpa only [map_mul] using (R.comm_zero i hi hi4 hig).eq)
  chain := hf (by rw [map_pow, map_mul, map_mul, map_mul, map_otherWord]; exact R.chain)
  lantern := hf (by
    simp only [map_mul, map_lanternWord]
    exact R.lantern)
  hyper := hf (by
    rw [map_mul, map_mul, map_hyperWord, map_holesWord]
    exact R.hyper.eq)

/-- Relations in two groups hold in the product. -/
theorem Relations.prod {G H : Type*} [Group G] [Group H] {x : ℕ → G} {y : ℕ → H}
    (R : Relations g x) (R' : Relations g y) : Relations g fun i => (x i, y i) := by
  set p : ℕ → G × H := fun i => (x i, y i)
  exact {
    three_le := R.three_le
    braid := fun i hi hi' => Prod.ext (R.braid i hi hi') (R'.braid i hi hi')
    comm := fun i j hi hij hj => Prod.ext (R.comm i j hi hij hj).eq (R'.comm i j hi hij hj).eq
    braid_zero := Prod.ext R.braid_zero R'.braid_zero
    comm_zero := fun i hi hi4 hig =>
      Prod.ext (R.comm_zero i hi hi4 hig).eq (R'.comm_zero i hi hi4 hig).eq
    chain := Prod.ext
      (R.chain.trans (congrArg (x 0 * ·) (map_otherWord (x := p) (MonoidHom.fst G H)).symm))
      (R'.chain.trans (congrArg (y 0 * ·) (map_otherWord (x := p) (MonoidHom.snd G H)).symm))
    lantern := Prod.ext R.lantern R'.lantern
    hyper := by
      refine Prod.ext ?_ ?_
      · show MonoidHom.fst G H (_ * _) = MonoidHom.fst G H (_ * _)
        rw [map_mul, map_mul, map_hyperWord, map_holesWord]
        exact R.hyper.eq
      · show MonoidHom.snd G H (_ * _) = MonoidHom.snd G H (_ * _)
        rw [map_mul, map_mul, map_hyperWord, map_holesWord]
        exact R'.hyper.eq }

/-- The twists round the first holes depend only on the first `2 g` members. -/
theorem holesWord_congr {G : Type*} [Group G] {x y : ℕ → G} (h : ∀ i ≤ 2 * g, x i = y i) :
    ∀ {j : ℕ}, j ≤ g → holesWord x j = holesWord y j
  | 0, _ => by simp [holesWord]
  | 1, hj => by simp [holesWord, h 1 (by omega)]
  | 2, hj => by simp [holesWord, h 0 (by omega)]
  | j + 3, hj => by
    simp [holesWord, widenMover, holesWord_congr h (j := j + 2) (by omega),
      holesWord_congr h (j := j + 1) (by omega), h (2 * j + 2) (by omega),
      h (2 * j + 3) (by omega), h (2 * j + 4) (by omega), h (2 * j + 5) (by omega),
      h (2 * j + 6) (by omega)]

/-- The relations depend only on the first `2 g` members. -/
theorem Relations.congr {G : Type*} [Group G] {x y : ℕ → G} (R : Relations g x)
    (h : ∀ i ≤ 2 * g, y i = x i) : Relations g y where
  three_le := R.three_le
  braid i hi hi' := by rw [h i (by omega), h (i + 1) hi']; exact R.braid i hi hi'
  comm i j hi hij hj := by rw [h i (by omega), h j hj]; exact R.comm i j hi hij hj
  braid_zero := by
    have := R.three_le
    rw [h 0 (by omega), h 4 (by omega)]; exact R.braid_zero
  comm_zero i hi hi4 hig := by
    rw [h 0 (by omega), h i hig]; exact R.comm_zero i hi hi4 hig
  chain := by
    have := R.three_le
    simpa [otherWord, otherMover, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      h 4 (by omega)] using R.chain
  lantern := by
    have := R.three_le
    simpa [lanternWord, shiftMover, skipMover, widenMover, h 0 (by omega), h 1 (by omega),
      h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega)]
      using R.lantern
  hyper := by
    have hd : downWord g y = downWord g x ∧ upWord g y = upWord g x := by
      constructor <;> simp only [downWord, upWord] <;>
        rw [List.map_congr_left fun i hi => h i (by
          obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hi; omega)]
    rw [hyperWord, hd.1, hd.2, holesWord_congr h le_rfl]
    exact R.hyper

/-- A family with the relations is complete if all maps onto it from groups with the relations
that they generate are injective. -/
theorem isComplete_of_injective {M : Type} [Group M] {a : ℕ → M} (hg : 3 ≤ g)
    (Ra : Relations g a)
    (h : ∀ (G : Type) [Group G] (x : ℕ → G), Relations g x →
      Subgroup.closure (Set.range fun i : Fin (2 * g + 1) => x i) = ⊤ →
        ∀ φ : G →* M, (∀ i ≤ 2 * g, φ (x i) = a i) → Function.Injective φ) :
    IsComplete g a := by
  intro Q _ y hy u hu
  set S := Set.range fun i : Fin (2 * g + 1) => (y i, a i) with hS
  set H : Subgroup (Q × M) := Subgroup.closure S
  let x : ℕ → H := fun i =>
    if hi : i ≤ 2 * g then ⟨(y i, a i), Subgroup.subset_closure ⟨⟨i, by omega⟩, rfl⟩⟩ else 1
  have hx : ∀ i ≤ 2 * g, (x i : Q × M) = (y i, a i) := fun i hi => by simp [x, hi]
  have Rx : Relations g x :=
    ((((hasRelations_iff hg).1 hy).prod Ra).congr hx).of_injective H.subtype H.subtype_injective
  have hgen : Subgroup.closure (Set.range fun i : Fin (2 * g + 1) => x i) = ⊤ := by
    refine Subgroup.map_injective H.subtype_injective ?_
    rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype, ← Set.range_comp]
    exact congrArg _ (congrArg Set.range (funext fun i => hx i (by omega)))
  have hinj := h H x Rx hgen ((MonoidHom.snd Q M).comp H.subtype) fun i hi => by
    simp [hx i hi]
  have key : ∀ (N : Type) [Group N] (f : H →* N),
      f (FreeGroup.lift (fun i : Fin (2 * g + 1) => x i) u) =
        FreeGroup.lift (fun i : Fin (2 * g + 1) => f (x i)) u := fun N _ f =>
    DFunLike.congr_fun (FreeGroup.ext_hom (f.comp _) _ fun i => by simp) u
  have h1 : FreeGroup.lift (fun i : Fin (2 * g + 1) => x i) u = 1 := by
    refine hinj ?_
    rw [key, map_one, ← hu]
    congr 2
    funext i
    simp [hx i (by omega)]
  have h2 := key Q ((MonoidHom.fst Q M).comp H.subtype)
  rw [h1, map_one] at h2
  refine Eq.trans ?_ h2.symm
  congr 2
  funext i
  simp [hx i (by omega)]

/-- A complete family detects the identity of a group with the relations that it generates. -/
theorem IsComplete.injective {G : Type} [Group G] {M : Type*} [Group M] {a : ℕ → M}
    (h : IsComplete g a) {x : ℕ → G} (hx : HasRelations g x)
    (hgen : Subgroup.closure (Set.range fun i : Fin (2 * g + 1) => x i) = ⊤) (φ : G →* M)
    (hφ : ∀ i ≤ 2 * g, φ (x i) = a i) : Function.Injective φ := by
  refine (injective_iff_map_eq_one φ).2 fun v hv => ?_
  obtain ⟨u, rfl⟩ : v ∈ (FreeGroup.lift fun i : Fin (2 * g + 1) => x i).range := by
    rw [FreeGroup.range_lift_eq_closure, hgen]; exact Subgroup.mem_top v
  refine h x hx u ?_
  rw [← hv, ← MonoidHom.comp_apply]
  exact DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun i => by simp [hφ i (by omega)]) u

end Surface.Wajnryb
