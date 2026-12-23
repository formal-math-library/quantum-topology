import Canon.Other.Proofs.StableHomotopy.HomotopyGroup

/-!
# Products of spectra

The product of two spectra is formed in each level, and its stable homotopy is the product of
theirs.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E F T : Spectrum}

/-- The product of two spectra, level by level. -/
def prod (E F : Spectrum) : Spectrum where
  space n := TopCat.of (E.space n × F.space n)
  base n := (E.base n, F.base n)
  structureMap n :=
    ⟨fun q : I × (E.space n × F.space n) =>
        (E.structureMap n (q.1, q.2.1), F.structureMap n (q.1, q.2.2)),
      ((map_continuous _).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        ((map_continuous _).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
  structureMap_collapse n t (x : E.space n × F.space n) h :=
    Prod.ext (E.structureMap_collapse n t x.1 (h.imp id (Or.imp id fun e => congrArg Prod.fst e)))
      (F.structureMap_collapse n t x.2 (h.imp id (Or.imp id fun e => congrArg Prod.snd e)))

/-- The projection to the first factor. -/
def prodFst (E F : Spectrum) : prod E F ⟶ E where
  app n := (⟨Prod.fst, continuous_fst⟩ : C(E.space n × F.space n, E.space n))
  map_base _ := rfl
  comm _ _ _ := rfl

/-- The projection to the second factor. -/
def prodSnd (E F : Spectrum) : prod E F ⟶ F where
  app n := (⟨Prod.snd, continuous_snd⟩ : C(E.space n × F.space n, F.space n))
  map_base _ := rfl
  comm _ _ _ := rfl

/-- The map to the product given by maps to the two factors. -/
def prodLift (φ : T ⟶ E) (ψ : T ⟶ F) : T ⟶ prod E F where
  app n := ((φ.app n).prodMk (ψ.app n) : C(T.space n, E.space n × F.space n))
  map_base n := Prod.ext (φ.map_base n) (ψ.map_base n)
  comm n t x := Prod.ext (φ.comm n t x) (ψ.comm n t x)

@[simp]
theorem prodLift_fst (φ : T ⟶ E) (ψ : T ⟶ F) : prodLift φ ψ ≫ prodFst E F = φ := rfl

@[simp]
theorem prodLift_snd (φ : T ⟶ E) (ψ : T ⟶ F) : prodLift φ ψ ≫ prodSnd E F = ψ := rfl

/-- Two loops of one stage, as a loop of the product. -/
def prodLoop {n m : ℕ} (f : Ω^ (Fin m) (E.space n) (E.base n))
    (g : Ω^ (Fin m) (F.space n) (F.base n)) :
    Ω^ (Fin m) ((prod E F).space n) ((prod E F).base n) :=
  ⟨(f.1.prodMk g.1 : C(_, E.space n × F.space n)), fun y hy => Prod.ext (f.2 y hy) (g.2 y hy)⟩

/-- A representative that is null-homotopic after some suspensions stays so after more. -/
theorem homotopic_const_of_le {k : ℤ} {a : E.Representative k} {i j : ℕ}
    (h : GenLoop.Homotopic (a.suspendIter i).loop GenLoop.const) (hij : i ≤ j) :
    GenLoop.Homotopic (a.suspendIter j).loop GenLoop.const := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact suspendLoop_const (E := E) ▸ homotopic_suspendLoop ih

/-- The stable homotopy of a product is the product of the stable homotopy of the factors. -/
theorem bijective_prod (E F : Spectrum) (k : ℤ) :
    Function.Bijective fun c : (prod E F).StableHomotopyGroup k =>
      (stableHomotopyMap (prodFst E F) k c, stableHomotopyMap (prodSnd E F) k c) := by
  let p : (prod E F).StableHomotopyGroup k →+ E.StableHomotopyGroup k × F.StableHomotopyGroup k :=
    ((AddMonoidHom.mk' _ (stableHomotopyMap_add (prodFst E F))).prod
      (AddMonoidHom.mk' _ (stableHomotopyMap_add (prodSnd E F))))
  refine ⟨(injective_iff_map_eq_zero p).2 fun c hc => ?_, fun ⟨a, b⟩ => ?_⟩
  · obtain ⟨a⟩ := c
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hc
    obtain ⟨i, hi⟩ : IsEventuallyNull (a.map (prodFst E F)) :=
      (congrArg isNullClass h₁).mpr ⟨0, .refl _⟩
    obtain ⟨j, hj⟩ : IsEventuallyNull (a.map (prodSnd E F)) :=
      (congrArg isNullClass h₂).mpr ⟨0, .refl _⟩
    refine mk_eq_const (E := prod E F) ⟨i + j, ?_⟩ _
    have hi' := homotopic_const_of_le hi (Nat.le_add_right i j)
    have hj' := homotopic_const_of_le hj (Nat.le_add_left j i)
    rw [← Representative.map_suspendIter] at hi' hj'
    revert hi' hj'
    generalize a.suspendIter (i + j) = d
    intro ⟨H⟩ ⟨K⟩
    exact ⟨⟨⟨⟨fun q => ((H q, K q) : E.space _ × F.space _),
      (map_continuous H).prodMk (map_continuous K)⟩,
      fun y => Prod.ext (H.apply_zero y) (K.apply_zero y),
      fun y => Prod.ext (H.apply_one y) (K.apply_one y)⟩,
      fun t y hy => Prod.ext (H.eq_fst t hy) (K.eq_fst t hy)⟩⟩
  · obtain ⟨N₁, h₁⟩ := exists_rep_at a
    obtain ⟨N₂, h₂⟩ := exists_rep_at b
    have h : ((((N₁ + N₂ + (-k).toNat : ℕ) : ℤ) + k).toNat : ℤ) = (N₁ + N₂ + (-k).toNat : ℕ) + k :=
      by omega
    obtain ⟨f, hf⟩ := h₁ _ _ h (by omega)
    obtain ⟨g, hg⟩ := h₂ _ _ h (by omega)
    exact ⟨.mk ⟨_, _, h, prodLoop f g⟩, Prod.ext hf hg⟩

end Spectrum

end StableHomotopy

end Canon

end
