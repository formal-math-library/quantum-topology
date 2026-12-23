import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.DiagramSegal
import Canon.PrTensor.Presentation.Proofs.Model.LevelHomExtension
import Canon.PrTensor.Presentation.Proofs.Model.LevelIconExtension
import Canon.PrTensor.Presentation.Proofs.Model.MoritaCondition
import Canon.PrTensor.Presentation.Proofs.Model.SingleColour
import Canon.PrTensor.Presentation.Proofs.Model.StringColumn
import Canon.PrTensor.Presentation.Proofs.Model.StringEnds
import Canon.PrTensor.Presentation.Proofs.Model.StringPoint

/-!
# Strings of length one on several points

For Morita level diagrams, morphisms of strings of length one are determined by and may be
prescribed on single colours, and so are the strings themselves once the ends are given.

Original citation: Segal, Categories and cohomology theories.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Mandell, An
inverse K-theory functor, arXiv:1002.3622, Construction 3.1 with Variant 3.4 (after Segal, 1974).
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P]

/-- The preimages of the point under the projections are the single points. -/
theorem SegalGamma.isSingleColour_proj (m : ℕ) :
    IsSingleColour fun i : Fin m ↦ (SegalGamma.colour (SegalGamma.proj m i)).toFun fun _ ↦ true :=
  fun a x ↦ by
    simp only [SegalGamma.colour, SegalGamma.proj]
    split_ifs with h
    · simp [h]
    · simp [h]

namespace LevelHom

variable {L L' : LevelData k m P}

/-- Morphisms which agree at the single points are isomorphic. -/
theorem nonempty_iso_of_single {single : Fin m → Fin m → Bool} (hs : IsSingleColour single)
    (hL : L.IsMoritaLevel) {F G : LevelHom L L'} (e : ∀ a, F.hom (single a) = G.hom (single a)) :
    Nonempty (F ≅ G) := by
  obtain ⟨θ, hθ⟩ := exists_icon_single hs hL (F := F) (G := G) fun a ↦ eqToHom (e a)
  obtain ⟨θ', hθ'⟩ := exists_icon_single hs hL (F := G) (G := F) fun a ↦ eqToHom (e a).symm
  refine ⟨⟨θ, θ', icon_ext_single hs hL fun a ↦ ?_, icon_ext_single hs hL fun a ↦ ?_⟩⟩
  · change θ.app (single a) ≫ θ'.app (single a) = 𝟙 (F.hom (single a))
    rw [hθ, hθ', eqToHom_trans, eqToHom_refl]
  · change θ'.app (single a) ≫ θ.app (single a) = 𝟙 (G.hom (single a))
    rw [hθ, hθ', eqToHom_trans, eqToHom_refl]

/-- Icons with equal restrictions to the points are equal. -/
theorem eq_of_pullback_proj (hL : L.IsMoritaLevel) {F G : LevelHom L L'} {c d : F ⟶ G}
    (e : ∀ i, (pullbackFunctor (SegalGamma.colour (SegalGamma.proj m i)) OrderHom.id).map c =
      (pullbackFunctor (SegalGamma.colour (SegalGamma.proj m i)) (OrderHom.id : P →o P)).map d) :
    c = d :=
  icon_ext_single (SegalGamma.isSingleColour_proj m) hL fun i ↦
    congrArg (fun ζ ↦ Icon.app ζ fun _ ↦ true) (e i)

/-- Icons of the restrictions to the points with invertible diagonal components are the
restrictions of one with invertible diagonal components. -/
theorem exists_icon_pullback_proj (hL : L.IsMoritaLevel) {F G : LevelHom L L'}
    (t : ∀ i, F.pullback (SegalGamma.colour (SegalGamma.proj m i)) (OrderHom.id : P →o P) ⟶
      G.pullback (SegalGamma.colour (SegalGamma.proj m i)) OrderHom.id)
    (ht : ∀ i, IsIsoDiag (t i)) :
    ∃ c : F ⟶ G, IsIsoDiag c ∧
      ∀ i, (pullbackFunctor (SegalGamma.colour (SegalGamma.proj m i)) OrderHom.id).map c = t i := by
  obtain ⟨c, hc⟩ := exists_icon_single (SegalGamma.isSingleColour_proj m) hL (F := F) (G := G)
    fun i ↦ (t i).app fun _ ↦ true
  refine ⟨c, fun S j X ↦ ?_, fun i ↦ icon_ext_single isSingleColour_one
    (hL.pullback _ OrderHom.id) fun _ ↦ hc i⟩
  have := isIso_app_of_single (SegalGamma.isSingleColour_proj m) hL c (le_refl j) (fun a ↦ by
    have : ∀ Y, IsIso (((c.app ((SegalGamma.colour (SegalGamma.proj m a)).toFun
        fun _ ↦ true)).app j j le_rfl).app Y) := fun Y ↦ by
      rw [hc a]
      exact ht a (fun _ ↦ true) j Y
    exact NatIso.isIso_of_isIso_app _) S
  change IsIso (((c.app S).app j j le_rfl).app X)
  infer_instance

end LevelHom

namespace moritaCondition

open LevelCondition

/-- Morphisms of strings of length `1` with given vertices on finitely many points are families of
morphisms of their restrictions to the points. -/
theorem restrictStrings_proj_bijective {V : Fin 2 → (moritaCondition k).Obj m P}
    (x y : (moritaCondition k).StringsWith V) :
    Function.Bijective fun (u : (⟨V, x⟩ : (moritaCondition k).StringCat m P (Fin 2)) ⟶ ⟨V, y⟩)
      (i : Fin m) ↦ (restrictStrings (C := moritaCondition k)
        (SegalGamma.colour (SegalGamma.proj m i)) OrderHom.id OrderHom.id).map u := by
  have hV : (V 0).1.IsMoritaLevel := (V 0).2.1
  refine ⟨fun u v h ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨η, rfl⟩ := ((moritaCondition k).stringIncl V).map_surjective u
    obtain ⟨θ, rfl⟩ := ((moritaCondition k).stringIncl V).map_surjective v
    refine congrArg _ (LevelString.hom_ext_edge (LevelHom.eq_of_pullback_proj hV fun i ↦ ?_))
    have e := ((moritaCondition k).stringIncl fun β ↦
      (V β).pullback (SegalGamma.colour (SegalGamma.proj m i)) OrderHom.id).map_injective
        (((restrictStrings_map_incl _ _ _ η).symm.trans (congrFun h i)).trans
          (restrictStrings_map_incl _ _ _ θ))
    exact congrArg (fun ζ ↦ LevelString.Icon.app ζ (Fin.zero_le (1 : Fin 2))) e
  · choose η hη using fun i ↦ ((moritaCondition k).stringIncl fun β ↦
      (V β).pullback (SegalGamma.colour (SegalGamma.proj m i)) OrderHom.id).map_surjective (w i)
    obtain ⟨c, hiso, hc⟩ := LevelHom.exists_icon_pullback_proj hV
      (F := x.map (Fin.zero_le (1 : Fin 2))) (G := y.map (Fin.zero_le (1 : Fin 2)))
      (fun i ↦ (η i).app (Fin.zero_le (1 : Fin 2))) fun i ↦ (η i).isIso_diag _
    obtain ⟨ξ, hξ⟩ := LevelString.exists_hom_edge c hiso
    exact ⟨((moritaCondition k).stringIncl V).map ξ, funext fun i ↦
      (restrictStrings_map_incl _ _ _ ξ).trans
        ((congrArg (((moritaCondition k).stringIncl _).map) (LevelString.hom_ext_edge
          ((congrArg (LevelHom.pullbackFunctor (SegalGamma.colour (SegalGamma.proj m i))
            OrderHom.id).map hξ).trans (hc i)))).trans (hη i))⟩

/-- Morphisms of strings of length `1` on finitely many points are families of those on each. -/
theorem tuple_hom_bijective {a : ℕ} {f g : (moritaCondition k).stringDiagram.cat m a 1}
    (h : (moritaCondition k).stringDiagram.SameEnds f g) :
    Function.Bijective fun (u : f ⟶ g) (i : Fin m) ↦
      ((moritaCondition k).stringDiagram.restrPoint i a 1).map u := by
  obtain ⟨V, x⟩ := f
  obtain ⟨W, y⟩ := g
  have hO : ∀ {m : ℕ} {P : Type} [Preorder P] (L : (moritaCondition k).Obj m P),
      L.pullback (ColourMap.id m) OrderHom.id = L := fun L ↦ Subtype.ext L.1.pullback_self
  obtain rfl : V = W := funext fun β ↦ by
    fin_cases β
    · exact (hO _).symm.trans ((congrFun (fst_eq (h 1).some.hom) 0).trans (hO _))
    · exact (hO _).symm.trans ((congrFun (fst_eq (h 0).some.hom) 0).trans (hO _))
  exact restrictStrings_proj_bijective (P := Fin (a + 1)) x y

/-- Strings of length `1` on the points, with restrictions of given diagrams as ends, come from a
string on all of them between these diagrams. -/
theorem exists_tuple_edge {a : ℕ} (z : Fin 2 → (moritaCondition k).stringDiagram.cat m a 0)
    (s : Fin m → (moritaCondition k).stringDiagram.cat 1 a 1)
    (h : ∀ i j, Nonempty (((moritaCondition k).stringDiagram.restrB 1 a (SimplexCategory.δ j)).obj
      (s i) ≅ ((moritaCondition k).stringDiagram.restrPoint i a 0).obj (z j))) :
    ∃ f : (moritaCondition k).stringDiagram.cat m a 1,
      (∀ j : Fin 2, Nonempty
        (((moritaCondition k).stringDiagram.restrB m a (SimplexCategory.δ j)).obj f ≅ z j)) ∧
      ∀ i, Nonempty (((moritaCondition k).stringDiagram.restrPoint i a 1).obj f ≅ s i) := by
  let A : (moritaCondition k).Obj m (Fin (a + 1)) := (z 1).1 0
  let B : (moritaCondition k).Obj m (Fin (a + 1)) := (z 0).1 0
  let φ (i : Fin m) : ColourMap 1 m := SegalGamma.colour (SegalGamma.proj m i)
  have hO : ∀ {m : ℕ} {P : Type} [Preorder P] (L : (moritaCondition k).Obj m P),
      L.pullback (ColourMap.id m) OrderHom.id = L := fun L ↦ Subtype.ext L.1.pullback_self
  have h₀ : ∀ i, (s i).1 0 = A.pullback (φ i) OrderHom.id := fun i ↦
    (hO _).symm.trans (congrFun (fst_eq (h i 1).some.hom) 0)
  have h₁ : ∀ i, (s i).1 1 = B.pullback (φ i) OrderHom.id := fun i ↦
    (hO _).symm.trans (congrFun (fst_eq (h i 0).some.hom) 0)
  have hF : ∀ i, ∃ F : LevelHom (A.1.pullback (φ i) OrderHom.id) (B.1.pullback (φ i) OrderHom.id),
      HEq ((s i).2.map (Fin.zero_le (1 : Fin 2))) F := fun i ↦ by
    have key : ∀ {X Y X' Y' : LevelData k 1 (Fin (a + 1))} (F : LevelHom X Y), X = X' → Y = Y' →
        ∃ F' : LevelHom X' Y', HEq F F' := by
      intro X Y X' Y' F e e'
      subst e e'
      exact ⟨F, HEq.rfl⟩
    exact key _ (congrArg Subtype.val (h₀ i)) (congrArg Subtype.val (h₁ i))
  choose F hF using hF
  obtain ⟨G, hG⟩ : ∃ G : LevelHom A.1 B.1,
      ∀ i, G.hom ((φ i).toFun fun _ ↦ true) = (F i).hom fun _ ↦ true := by
    rcases m with _ | m
    · have e : A = B := Subsingleton.elim A B
      exact ⟨e ▸ LevelHom.id A.1, fun i ↦ i.elim0⟩
    · exact LevelHom.exists_levelHom A.2.1 B.2.1 φ (SegalGamma.isSingleColour_proj _) F 0
  obtain ⟨f, hf₁, hf₀, V, e₀, e₁, i₀, i₁, G', hG', rfl⟩ :=
    exists_string_ends (C := moritaCondition k) (z 1) (z 0) G
  have hA : V 0 = A := (hO _).symm.trans
    (congrFun (congrArg Sigma.fst hf₁) 0)
  have hB : V 1 = B := (hO _).symm.trans
    (congrFun (congrArg Sigma.fst hf₀) 0)
  refine ⟨⟨V, LevelString.between (V := fun β ↦ (V β).1) G' i₀ i₁⟩, fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j
    · exact ⟨eqToIso hf₀⟩
    · exact ⟨eqToIso hf₁⟩
  obtain ⟨e⟩ := LevelHom.nonempty_iso_of_single isSingleColour_one
    (A.2.1.pullback (φ i) OrderHom.id) (F := G.pullback (φ i) OrderHom.id) (G := F i)
    fun _ ↦ hG i
  have key : ∀ {X Y X' Y' : LevelData k m (Fin (a + 1))} {H : LevelHom X Y} {H' : LevelHom X' Y'},
      X = X' → Y = Y' → HEq H H' →
        HEq (H.pullback (φ i) OrderHom.id) (H'.pullback (φ i) OrderHom.id) := by
    intro X Y X' Y' H H' e e' he
    subst e e'
    cases eq_of_heq he
    rfl
  exact nonempty_iso_of_vertices (funext fun β ↦ by
      fin_cases β
      · exact (congrArg (fun L : (moritaCondition k).Obj m (Fin (a + 1)) ↦
          L.pullback (φ i) OrderHom.id) hA).trans (h₀ i).symm
      · exact (congrArg (fun L : (moritaCondition k).Obj m (Fin (a + 1)) ↦
          L.pullback (φ i) OrderHom.id) hB).trans (h₁ i).symm) e
    (congrArg (fun L : (moritaCondition k).Obj m (Fin (a + 1)) ↦
      L.1.pullback (φ i) OrderHom.id) hA)
    (congrArg (fun L : (moritaCondition k).Obj m (Fin (a + 1)) ↦
      L.1.pullback (φ i) OrderHom.id) hB)
    (key (congrArg Subtype.val hA) (congrArg Subtype.val hB) hG') (hF i)

end moritaCondition

end BraidedDualizability.TensModel

end
