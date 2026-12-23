import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat
import Mathlib.Topology.Instances.AddCircle.Defs

open Set

structure OrientedZeroManifold where
  Pt : Type
  [fintype : Fintype Pt]
  isPlus : Pt → Bool
  balanced : Fintype.card {x // isPlus x = true} = Fintype.card {x // isPlus x = false}

attribute [instance] OrientedZeroManifold.fintype

def OrientedZeroManifold.std (n : ℕ) : OrientedZeroManifold where
  Pt := Fin (2 * n)
  isPlus k := decide ((k : ℕ) < n)
  balanced := by
    have h1 : Fintype.card {k : Fin (2 * n) // decide ((k : ℕ) < n) = true} = n := by
      simp [Fintype.card_subtype, Fin.card_filter_val_lt]; omega
    have h2 : Fintype.card {k : Fin (2 * n) // decide ((k : ℕ) < n) = false} = n := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := fun k : Fin (2 * n) =>
        ¬ decide ((k : ℕ) < n) = true) (fun k => by simp)), Fintype.card_subtype_compl, h1,
        Fintype.card_fin]
      omega
    exact h1.trans h2.symm

instance OrientedZeroManifold.isEmpty_std_zero : IsEmpty (OrientedZeroManifold.std 0).Pt :=
  ⟨fun k : Fin (2 * 0) => absurd k.2 (by omega)⟩

namespace OneCobordism

abbrev Tail (M N : OrientedZeroManifold) : Type :=
  {x : M.Pt // M.isPlus x = true} ⊕ {y : N.Pt // N.isPlus y = false}

abbrev Head (M N : OrientedZeroManifold) : Type :=
  {x : M.Pt // M.isPlus x = false} ⊕ {y : N.Pt // N.isPlus y = true}

end OneCobordism

@[ext]
structure OneCobordism (M N : OrientedZeroManifold) where
  arc : OneCobordism.Tail M N ≃ OneCobordism.Head M N
  circles : ℕ

namespace OneCobordism

variable {M N : OrientedZeroManifold}

abbrev space (c : OneCobordism M N) : Type :=
  (Σ _ : Tail M N, unitInterval) ⊕ (Σ _ : Fin c.circles, AddCircle (1 : ℝ))

def boundary (c : OneCobordism M N) : M.Pt ⊕ N.Pt → c.space
  | .inl x => if h : M.isPlus x = true then .inl ⟨.inl ⟨x, h⟩, 0⟩
      else .inl ⟨c.arc.symm (.inl ⟨x, by simpa using h⟩), 1⟩
  | .inr y => if h : N.isPlus y = true then .inl ⟨c.arc.symm (.inr ⟨y, h⟩), 1⟩
      else .inl ⟨.inr ⟨y, by simpa using h⟩, 0⟩

def IsBasic (c : OneCobordism M N) : Prop :=
  ∀ p : c.space, ∃ q ∈ connectedComponent p, q ∈ range c.boundary

def flip (c : OneCobordism M N) : OneCobordism N M where
  arc := (Equiv.sumComm _ _).trans (c.arc.symm.trans (Equiv.sumComm _ _))
  circles := c.circles

def vert (M : OrientedZeroManifold) : OneCobordism M M where
  arc := Equiv.sumComm _ _
  circles := 0

variable {E : OrientedZeroManifold} [IsEmpty E.Pt]

def cap (b : OneCobordism E N) : {y : N.Pt // N.isPlus y = false} ≃ {y // N.isPlus y = true} :=
  (Equiv.emptySum _ _).symm.trans (b.arc.trans (Equiv.emptySum _ _))

def capCup (b : OneCobordism E N) : OneCobordism N N where
  arc := Equiv.sumCongr b.cap.symm b.cap
  circles := b.circles + b.circles

abbrev contraction (b : OneCobordism E N) : Type := b.space × unitInterval

def contractionSource (b : OneCobordism E N) : b.capCup.space → b.contraction
  | .inl ⟨.inl x, t⟩ => (.inl ⟨.inr (b.cap.symm x), unitInterval.symm t⟩, 0)
  | .inl ⟨.inr y, t⟩ => (.inl ⟨.inr y, t⟩, 1)
  | .inr ⟨j, θ⟩ => (finSumFinEquiv.symm j).elim (fun j => (.inr ⟨j, -θ⟩, 0))
      (fun j => (.inr ⟨j, θ⟩, 1))

def contractionTarget (b : OneCobordism E N) : (vert N).space → b.contraction
  | .inl ⟨.inl x, t⟩ => (.inl ⟨.inr (b.cap.symm x), 1⟩, t)
  | .inl ⟨.inr y, t⟩ => (.inl ⟨.inr y, 0⟩, unitInterval.symm t)
  | .inr ⟨j, _⟩ => j.elim0

end OneCobordism

abbrev StdCobordism (m n : ℕ) : Type :=
  OneCobordism (OrientedZeroManifold.std n) (OrientedZeroManifold.std m)

namespace StdCobordism

def cobHat (m n : ℕ) : Set (StdCobordism m n) := univ

def cob (m n : ℕ) : Set (StdCobordism m n) := {c | c.IsBasic}

def cobFromZero (n : ℕ) : Set (StdCobordism n 0) := cob n 0

end StdCobordism
