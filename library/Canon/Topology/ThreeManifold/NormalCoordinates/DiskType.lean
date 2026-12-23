import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fin.Basic

namespace PLManifold

variable {E : Type*} [DecidableEq E]

def vertexSplittings (s : Finset E) : Finset (Sym2 (Finset E)) :=
  (s.powerset.filter fun A => A.Nonempty ∧ A ≠ s).image fun A => s(A, s \ A)

abbrev DiskType (s : Finset E) : Type _ :=
  {d : Sym2 (Finset E) // d ∈ vertexSplittings s}

namespace DiskType

variable {s : Finset E}

def Separates (d : DiskType s) (x y : E) : Prop :=
  Sym2.lift ⟨fun A B => (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A), fun _ _ => propext or_comm⟩ d.1

def IsTriangle (d : DiskType s) : Prop :=
  Sym2.lift ⟨fun A B => A.card = 1 ∨ B.card = 1, fun _ _ => propext or_comm⟩ d.1

def IsQuadrilateral (d : DiskType s) : Prop :=
  Sym2.lift ⟨fun A B => A.card = 2 ∧ B.card = 2, fun _ _ => propext and_comm⟩ d.1

instance instDecidableSeparates (d : DiskType s) (x y : E) : Decidable (d.Separates x y) := by
  unfold Separates
  generalize d.1 = q
  exact Quot.recOnSubsingleton q fun p =>
    inferInstanceAs (Decidable ((x ∈ p.1 ∧ y ∈ p.2) ∨ (x ∈ p.2 ∧ y ∈ p.1)))

instance instDecidableIsTriangle (d : DiskType s) : Decidable d.IsTriangle := by
  unfold IsTriangle
  generalize d.1 = q
  exact Quot.recOnSubsingleton q fun p =>
    inferInstanceAs (Decidable (p.1.card = 1 ∨ p.2.card = 1))

instance instDecidableIsQuadrilateral (d : DiskType s) : Decidable d.IsQuadrilateral := by
  unfold IsQuadrilateral
  generalize d.1 = q
  exact Quot.recOnSubsingleton q fun p =>
    inferInstanceAs (Decidable (p.1.card = 2 ∧ p.2.card = 2))

end DiskType

theorem vertexSplittings_map {F : Type*} [DecidableEq F] (f : E ↪ F) (s : Finset E) :
    vertexSplittings (s.map f) =
      (vertexSplittings s).image (Sym2.map (Finset.map f)) := by
  ext p
  simp only [vertexSplittings, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨A, ⟨hA, hne, hns⟩, rfl⟩
    obtain ⟨B, hB, rfl⟩ := Finset.subset_map_iff.mp hA
    refine ⟨s(B, s \ B), ⟨B, ⟨hB, ?_, ?_⟩, rfl⟩, ?_⟩
    · simpa using hne
    · rintro rfl
      exact hns rfl
    · simp [Finset.map_sdiff]
  · rintro ⟨q, ⟨B, ⟨hB, hne, hns⟩, rfl⟩, rfl⟩
    refine ⟨B.map f, ⟨Finset.map_subset_map.mpr hB, by simpa using hne, ?_⟩, ?_⟩
    · intro h
      exact hns (Finset.map_injective f h)
    · simp [Finset.map_sdiff]

omit [DecidableEq E] in
theorem exists_fin_four_map_eq {s : Finset E} (hs : s.card = 4) :
    ∃ e : Fin 4 ↪ E, (Finset.univ : Finset (Fin 4)).map e = s := by
  let g : Fin 4 ≃ s := (s.equivFinOfCardEq hs).symm
  refine ⟨g.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact (g i).2
  · intro hx
    exact ⟨g.symm ⟨x, hx⟩, by simp⟩

theorem card_vertexSplittings_of_card_eq_four {s : Finset E} (hs : s.card = 4) :
    (vertexSplittings s).card = 7 := by
  obtain ⟨e, rfl⟩ := exists_fin_four_map_eq hs
  have key : (vertexSplittings (Finset.univ : Finset (Fin 4))).card = 7 := by decide
  rw [vertexSplittings_map,
    Finset.card_image_of_injective _ (Sym2.map.injective (Finset.map_injective e)), key]

theorem card_diskType_of_card_eq_four {s : Finset E} (hs : s.card = 4) :
    Fintype.card (DiskType s) = 7 := by
  rw [Fintype.card_coe, card_vertexSplittings_of_card_eq_four hs]

theorem exists_diskType_equiv_map (e : Fin 4 ↪ E) :
    ∃ Φ : DiskType (Finset.univ : Finset (Fin 4)) ≃ DiskType ((Finset.univ).map e),
      ∀ d, (Φ d).1 = Sym2.map (Finset.map e) d.1 := by
  have hmem : ∀ d : DiskType (Finset.univ : Finset (Fin 4)),
      Sym2.map (Finset.map e) d.1 ∈ vertexSplittings ((Finset.univ).map e) := fun d => by
    rw [vertexSplittings_map]
    exact Finset.mem_image_of_mem _ d.2
  let Φ : DiskType (Finset.univ : Finset (Fin 4)) → DiskType ((Finset.univ).map e) :=
    fun d => ⟨_, hmem d⟩
  have hinj : Function.Injective Φ := fun a b h =>
    Subtype.ext (Sym2.map.injective (Finset.map_injective e) (congrArg Subtype.val h))
  have hsurj : Function.Surjective Φ := by
    rintro ⟨q, hq⟩
    rw [vertexSplittings_map, Finset.mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨⟨p, hp⟩, rfl⟩
  exact ⟨Equiv.ofBijective Φ ⟨hinj, hsurj⟩, fun _ => rfl⟩

theorem card_isTriangle_of_card_eq_four {s : Finset E} (hs : s.card = 4) :
    Fintype.card {d : DiskType s // d.IsTriangle} = 4 := by
  obtain ⟨e, rfl⟩ := exists_fin_four_map_eq hs
  obtain ⟨Φ, hΦ⟩ := exists_diskType_equiv_map e
  have h : ∀ d, d.IsTriangle ↔ (Φ d).IsTriangle := by
    intro d
    obtain ⟨p, hp⟩ := d
    simp only [DiskType.IsTriangle, hΦ]
    induction p using Sym2.inductionOn with
    | hf A B => simp [Finset.card_map]
  rw [← Fintype.card_congr (Φ.subtypeEquiv h)]
  decide

theorem card_isQuadrilateral_of_card_eq_four {s : Finset E} (hs : s.card = 4) :
    Fintype.card {d : DiskType s // d.IsQuadrilateral} = 3 := by
  obtain ⟨e, rfl⟩ := exists_fin_four_map_eq hs
  obtain ⟨Φ, hΦ⟩ := exists_diskType_equiv_map e
  have h : ∀ d, d.IsQuadrilateral ↔ (Φ d).IsQuadrilateral := by
    intro d
    obtain ⟨p, hp⟩ := d
    simp only [DiskType.IsQuadrilateral, hΦ]
    induction p using Sym2.inductionOn with
    | hf A B => simp [Finset.card_map]
  rw [← Fintype.card_congr (Φ.subtypeEquiv h)]
  decide

end PLManifold
