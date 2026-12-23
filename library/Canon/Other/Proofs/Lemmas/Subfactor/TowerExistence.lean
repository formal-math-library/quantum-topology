import Canon.Other.Proofs.Lemmas.Subfactor.FrameIndex

/-!
# Existence of the Jones tower of a finite index subfactor

The basic construction of a finite index subfactor is a II₁ factor in which `M` has finite index,
so it can be iterated.

## Main results

* `Canon.Subfactor.nonempty_jonesTower`
-/

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

/-- The index of `M` in the basic construction is the index of `N` in `M`. -/
theorem exists_rightFrame_index_range {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]
    [IIOneFactor M] (N : Subfactor M) (hN : N.HasFiniteIndex) :
    ∃ F : N.RightFrame, F.range.index = N.index := by
  obtain ⟨F, hF⟩ := N.exists_rightFrame hN
  exact ⟨F, F.index_range.trans hF⟩

/-- A finite index subfactor, as a step of the tower. -/
structure TowerStep : Type (u + 1) where
  /-- The larger factor. -/
  carrier : Type u
  [instCStarAlgebra : CStarAlgebra carrier]
  [instFiniteVonNeumannAlgebra : FiniteVonNeumannAlgebra carrier]
  [instIIOneFactor : IIOneFactor carrier]
  /-- The smaller factor. -/
  sub : Subfactor carrier
  hasFiniteIndex : sub.HasFiniteIndex

namespace TowerStep

noncomputable instance (S : TowerStep.{u}) : CStarAlgebra S.carrier := S.instCStarAlgebra

noncomputable instance (S : TowerStep.{u}) : FiniteVonNeumannAlgebra S.carrier :=
  S.instFiniteVonNeumannAlgebra

instance (S : TowerStep.{u}) : IIOneFactor S.carrier := S.instIIOneFactor

/-- A chosen right frame of a step. -/
noncomputable def frame (S : TowerStep.{u}) : S.sub.RightFrame :=
  (exists_rightFrame_index_range S.sub S.hasFiniteIndex).choose

/-- The next step of the tower. -/
noncomputable def next (S : TowerStep.{u}) : TowerStep.{u} where
  carrier := S.frame.Carrier
  sub := S.frame.range
  hasFiniteIndex := by
    show S.frame.range.index ≠ ⊤
    rw [show S.frame.range.index = S.sub.index from
      (exists_rightFrame_index_range S.sub S.hasFiniteIndex).choose_spec]
    exact S.hasFiniteIndex

end TowerStep

section

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- The steps of the tower of `N ⊂ M`. -/
noncomputable def towerStep (N : Subfactor M) (hN : N.HasFiniteIndex) : ℕ → TowerStep.{u}
  | 0 => ⟨M, N, hN⟩
  | n + 1 => (towerStep N hN n).next

/-- The factors of the tower of `N ⊂ M`. -/
def towerObj (N : Subfactor M) (hN : N.HasFiniteIndex) : ℕ → Type u
  | 0 => N
  | n + 1 => (towerStep N hN n).carrier

variable (N : Subfactor M) (hN : N.HasFiniteIndex)

noncomputable instance instCStarAlgebraTowerObj : ∀ n, CStarAlgebra (towerObj N hN n)
  | 0 => inferInstanceAs (CStarAlgebra N)
  | n + 1 => inferInstanceAs (CStarAlgebra (towerStep N hN n).carrier)

noncomputable instance instFiniteVonNeumannAlgebraTowerObj :
    ∀ n, FiniteVonNeumannAlgebra (towerObj N hN n)
  | 0 => inferInstanceAs (FiniteVonNeumannAlgebra N)
  | n + 1 => inferInstanceAs (FiniteVonNeumannAlgebra (towerStep N hN n).carrier)

instance instIIOneFactorTowerObj : ∀ n, IIOneFactor (towerObj N hN n)
  | 0 => inferInstanceAs (IIOneFactor N)
  | n + 1 => inferInstanceAs (IIOneFactor (towerStep N hN n).carrier)

/-- The Jones tower of a finite index subfactor. -/
noncomputable def jonesTowerOfFiniteIndex : N.JonesTower where
  obj := towerObj N hN
  incl
    | 0 => N.toStarSubalgebra.subtype
    | n + 1 => (towerStep N hN n).frame.incl
  tr_incl
    | 0, _ => rfl
    | n + 1, x => (towerStep N hN n).frame.tr_incl x
  sub n := (towerStep N hN n).sub
  coe_sub
    | 0 => Subtype.range_coe.symm
    | _ + 1 => rfl
  iso₀ := StarAlgEquiv.refl ℂ _
  iso₁ := StarAlgEquiv.refl ℂ _
  tr_iso₁ _ := rfl
  incl_iso₀ _ := rfl
  proj n := (towerStep N hN n).frame.proj
  isBasicConstruction n := (towerStep N hN n).frame.isBasicConstruction

/-- A subfactor of finite index has a Jones tower. -/
theorem nonempty_jonesTower (hN : N.HasFiniteIndex) : Nonempty N.JonesTower :=
  ⟨jonesTowerOfFiniteIndex N hN⟩

end

end Canon.Subfactor
