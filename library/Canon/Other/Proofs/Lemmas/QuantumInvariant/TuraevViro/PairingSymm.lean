import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PairingValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.BlockRename
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Unique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.Cylinder.FlatteningMap

/-!
# The pairing of states is symmetric

In a spherical category the states of a word and of the reversed word pair to the same scalar
in either order. With the ends renamed apart, both scalars are values of the two blocks.

## Main results

* `Canon.TuraevViro.statePairing_reverseEnds`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.TuraevViro

universe w v u t t'

open StringNet (renameEnd renameEnds endsObject_renameEnds Block)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type t} {κ' : Type t'} (F : κ' → C) (g : κ → κ')

/-- The nested pairs of a renamed word are those of the word. -/
theorem endsPairing_renameEnds : ∀ L : List (TangleEnd κ),
    HEq (endsPairing F (renameEnds g L)) (endsPairing (F ∘ g) L)
  | [] => HEq.rfl
  | a :: L => by
    have key : ∀ {R R' X X' A A' B B' T T' : C} (_ : R = R') (_ : X = X') (_ : A = A') (_ : B = B')
        (_ : T = T') (p : ExactPairing A B) (p' : ExactPairing A' B') (_ : HEq p p')
        (P : ExactPairing R X) (P' : ExactPairing R' X') (_ : HEq P P')
        (i : T ≅ R ⊗ A) (i' : T' ≅ R' ⊗ A') (_ : HEq i.hom i'.hom),
        HEq (@exactPairingCongrLeft _ _ _ _ _ _ (@ExactPairing.tensor C _ _ R A X B P p) i)
          (@exactPairingCongrLeft _ _ _ _ _ _ (@ExactPairing.tensor C _ _ R' A' X' B' P' p')
              i') := by
      rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl p p' hp P P' hP i i' hi
      rw [eq_of_heq hp, eq_of_heq hP, Iso.ext (eq_of_heq hi)]
    have hwhisk : ∀ {R R' : C} (_ : R = R') {P Q : C} (f : P ⟶ Q), HEq (R ◁ f) (R' ◁ f) := by
      rintro _ _ rfl _ _ f; rfl
    have hR : endsObject F (reverseEnds (renameEnds g L)) = endsObject (F ∘ g) (reverseEnds L) := by
      rw [show reverseEnds (renameEnds g L) = renameEnds g (reverseEnds L) from
          reverseEnds_map_mapEnd g L]
      exact endsObject_renameEnds F g _
    have hT : endsObject F (reverseEnds (renameEnds g L) ++ [(renameEnd g a).flip]) =
        endsObject (F ∘ g) (reverseEnds L ++ [a.flip]) := by
      rw [← endsObject_renameEnds F g (reverseEnds L ++ [a.flip])]
      simp [renameEnds, show reverseEnds (L.map (renameEnd g)) = (reverseEnds L).map
          (renameEnd g) from reverseEnds_map_mapEnd g L, TangleEnd.flip]
    refine key hR (endsObject_renameEnds F g L) rfl rfl hT _ _ ?_ _ _
      (endsPairing_renameEnds L) _ _ ?_
    · obtain ⟨e, _ | _⟩ := a <;> exact HEq.rfl
    · have h := tensorListAppendIso_relabel (f := endObject (F ∘ g)) (f' := endObject F)
        (g := renameEnd g) (fun _ => rfl) (reverseEnds L) [a.flip]
      rw [show (reverseEnds L).map (renameEnd g) = reverseEnds (renameEnds g L) from
        (reverseEnds_map_mapEnd g L).symm] at h
      exact heq_comp hT (congrArg₂ _ hR rfl) (congrArg₂ _ hR rfl) h
        (hwhisk hR _)

variable [Preadditive C] (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- Renamed states pair as the states do. -/
theorem statePairing_renameEnds (L : List (TangleEnd κ))
    {φ : 𝟙_ C ⟶ endsObject (F ∘ g) L} {φ' : 𝟙_ C ⟶ endsObject F (renameEnds g L)} (hφ : HEq φ' φ)
    {ψ : 𝟙_ C ⟶ endsObject (F ∘ g) (reverseEnds L)}
    {ψ' : 𝟙_ C ⟶ endsObject F (reverseEnds (renameEnds g L))} (hψ : HEq ψ' ψ) :
    statePairing F k (renameEnds g L) φ' ψ' = statePairing (F ∘ g) k L φ ψ := by
  have key : ∀ {X X' R R' : C} (_ : X = X') (_ : R = R') (P : ExactPairing R X)
      (P' : ExactPairing R' X') (_ : HEq P P') (f : 𝟙_ C ⟶ X) (f' : 𝟙_ C ⟶ X') (_ : HEq f f')
      (h : 𝟙_ C ⟶ R) (h' : 𝟙_ C ⟶ R') (_ : HEq h h'),
      endScalar k (catTrace (f ≫ (ρ_ X).inv ≫ X ◁ (h ≫ (ρ_ _).inv) ≫ (α_ _ _ _).inv ≫
          @ExactPairing.evaluation C _ _ R X P ▷ 𝟙_ C ≫ (λ_ _).hom)) =
        endScalar k (catTrace (f' ≫ (ρ_ X').inv ≫ X' ◁ (h' ≫ (ρ_ _).inv) ≫ (α_ _ _ _).inv ≫
          @ExactPairing.evaluation C _ _ R' X' P' ▷ 𝟙_ C ≫ (λ_ _).hom)) := by
    rintro _ _ _ _ rfl rfl P P' hP f f' hf h h' hh
    rw [eq_of_heq hP, eq_of_heq hf, eq_of_heq hh]
  show endScalar k (catTrace (φ' ≫ bendState F k _ ψ')) =
    endScalar k (catTrace (φ ≫ bendState (F ∘ g) k L ψ))
  rw [bendState_apply, bendState_apply]
  exact key (endsObject_renameEnds F g L) (by
    rw [show reverseEnds (renameEnds g L) = renameEnds g (reverseEnds L) from
        reverseEnds_map_mapEnd g L]
    exact endsObject_renameEnds F g _) _ _ (endsPairing_renameEnds F g L) _ _ hφ _ _ hψ

variable {F g}

/-- Pairings on equal words agree. -/
theorem statePairing_congr_word {L L' : List (TangleEnd κ')} (h : L = L')
    {φ : 𝟙_ C ⟶ endsObject F L} {φ' : 𝟙_ C ⟶ endsObject F L'}
    {ψ : 𝟙_ C ⟶ endsObject F (reverseEnds L)} {ψ' : 𝟙_ C ⟶ endsObject F (reverseEnds L')}
    (hφ : HEq φ φ') (hψ : HEq ψ ψ') :
    statePairing F k L φ ψ = statePairing F k L' φ' ψ' := by
  subst h
  rw [eq_of_heq hφ, eq_of_heq hψ]

/-- States pair to the same scalar in either order when the word repeats no edge. -/
theorem statePairing_reverseEnds_of_nodup {L : List (TangleEnd κ')}
    (hn : (reverseEnds L ++ L).Nodup) (φ : 𝟙_ C ⟶ endsObject F L)
    (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds L))
    {φ' : 𝟙_ C ⟶ endsObject F (reverseEnds (reverseEnds L))} (hφ : HEq φ' φ) :
    statePairing F k (reverseEnds L) ψ φ' = statePairing F k L φ ψ := by
  have hL : reverseEnds (reverseEnds L) = L := reverseEnds_reverseEnds L
  have h := Block.evaluates_statePairing k (reverseEnds L) ψ φ'
  rw [show (⟨reverseEnds (reverseEnds L), φ'⟩ : Block F) = ⟨L, φ⟩ from Block.ext' hL hφ] at h
  have h' := Block.Evaluates.unique (by simpa [Block.darts] using hn)
    (Block.Evaluates.similar (Block.Similar.of_perm (List.Perm.swap _ _ [])) h)
    (Block.evaluates_statePairing k L φ ψ)
  simpa [endScalar_smul_id] using congrArg (endScalar k) h'

variable (F) in
/-- States of a word and of the reversed word pair to the same scalar in either order. -/
theorem statePairing_reverseEnds (L : List (TangleEnd κ')) (φ : 𝟙_ C ⟶ endsObject F L)
    (ψ : 𝟙_ C ⟶ endsObject F (reverseEnds L))
    {φ' : 𝟙_ C ⟶ endsObject F (reverseEnds (reverseEnds L))} (hφ : HEq φ' φ) :
    statePairing F k (reverseEnds L) ψ φ' = statePairing F k L φ ψ := by
  obtain ⟨m, g, L₀, rfl, hn⟩ : ∃ (m : ℕ) (g : Fin m → κ') (L₀ : List (TangleEnd (Fin m))),
      renameEnds g L₀ = L ∧ (L₀.map Prod.fst).Nodup :=
    ⟨L.length, fun i => L[i].1, List.ofFn fun i => (i, L[i].2),
      by rw [renameEnds, List.map_ofFn]; exact List.ofFn_getElem,
      by rw [List.map_ofFn]; exact List.nodup_ofFn.2 fun _ _ h => h⟩
  have hrev : ∀ l, renameEnds g (reverseEnds l) = reverseEnds (renameEnds g l) :=
    fun l => (reverseEnds_map_mapEnd g l).symm
  have hX : endsObject F (renameEnds g L₀) = endsObject (F ∘ g) L₀ := endsObject_renameEnds F g L₀
  have hR : endsObject F (reverseEnds (renameEnds g L₀)) =
      endsObject (F ∘ g) (reverseEnds L₀) := by rw [← hrev]; exact endsObject_renameEnds F g _
  have hRR : endsObject (F ∘ g) L₀ = endsObject (F ∘ g) (reverseEnds (reverseEnds L₀)) := by
    rw [reverseEnds_reverseEnds]
  have hd : (reverseEnds L₀ ++ L₀).Nodup := by
    rw [reverseEnds_eq, ← List.map_reverse, List.nodup_append]
    refine ⟨(List.nodup_reverse.2 hn.of_map).map fun a b e => ?_, hn.of_map, ?_⟩
    · simpa [TangleEnd.flip, Prod.ext_iff] using e
    · intro a ha b hb e
      subst e
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
      exact (fun e => by simpa [TangleEnd.flip] using congrArg Prod.snd e : TangleEnd.flip c ≠ c)
        (List.inj_on_of_nodup_map hn hb (List.mem_reverse.1 hc) rfl)
  have h := statePairing_reverseEnds_of_nodup k hd (φ ≫ eqToHom hX) (ψ ≫ eqToHom hR)
    (φ' := (φ ≫ eqToHom hX) ≫ eqToHom hRR) (comp_eqToHom_heq ..)
  rw [← statePairing_renameEnds F g k L₀ (comp_eqToHom_heq φ hX).symm
    (comp_eqToHom_heq ψ hR).symm] at h
  rw [← h]
  have key : ∀ {w : List (TangleEnd κ')} (_ : renameEnds g (reverseEnds L₀) = w)
      (u : 𝟙_ C ⟶ endsObject F w) (v : 𝟙_ C ⟶ endsObject F (reverseEnds w)),
      HEq u (ψ ≫ eqToHom hR) → HEq v ((φ ≫ eqToHom hX) ≫ eqToHom hRR) →
      statePairing F k w u v = statePairing (F ∘ g) k (reverseEnds L₀) (ψ ≫ eqToHom hR)
        ((φ ≫ eqToHom hX) ≫ eqToHom hRR) := by
    rintro w rfl u v hu hv
    exact statePairing_renameEnds F g k _ hu hv
  exact key (hrev L₀) ψ φ' (comp_eqToHom_heq ψ hR).symm
    (hφ.trans ((comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _)).symm)

end Canon.TuraevViro

end
