import Canon.Knot.Movie.Sanity
import Canon.Lemmas.Knot.Cobordism.StepReverse
import Canon.Published2.ReversedMovie

/-!
# Tests for movies read backwards

* A step read backwards twice is the step; a birth is no death, so that it is not its own reverse.
* If a step shows a link cobordism, then the step read backwards shows it turned upside down, and
  the same holds for movies.
* A birth followed by a saddle is read backwards as a saddle followed by a death, and the movie of
  the birth of a circle as the movie of its death.
-/

namespace Published2.ReversedMovie.Sanity

open Knot

variable {X Y Z : Σ P : Diagram.PD, P.Orientation}

/-! ### Steps -/

/-- Births and deaths are exchanged, and the other kinds are kept. -/
theorem kind_step (s : MovieStep X Y) :
    (s.kind = .birth → (step s).kind = .death) ∧ (s.kind = .death → (step s).kind = .birth) ∧
      (s.kind = .saddle → (step s).kind = .saddle) ∧
      (s.kind = .reidemeister → (step s).kind = .reidemeister) ∧
      (s.kind = .isotopy → (step s).kind = .isotopy) := by
  obtain ⟨k, r⟩ := s
  cases k <;> simp [step, MovieStep.kind]

/-- What the step carries from the first diagram to the second is carried back. -/
theorem relations_step (s : MovieStep X Y) :
    (∀ d d', (step s).dart d' d ↔ s.dart d d') ∧ (∀ j j', (step s).loop j' j ↔ s.loop j j') ∧
      (∀ d j', (step s).loopDart j' d ↔ s.dartLoop d j') ∧
      ∀ j d', (step s).dartLoop d' j ↔ s.loopDart j d' :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- The reverse of a step in the library is the step read backwards. -/
theorem step_eq_reverse (s : MovieStep X Y) : step s = s.reverse := by
  obtain ⟨k, r⟩ := s
  cases k <;> rfl

/-- A step read backwards twice is the step. -/
theorem step_step (s : MovieStep X Y) : step (step s) = s := by
  rw [step_eq_reverse, step_eq_reverse, MovieStep.reverse_reverse]

/-- If a link cobordism is the elementary cobordism of a step, then the cobordism turned upside down
is the elementary cobordism of the step read backwards. -/
theorem isRealizedBy_step {s : MovieStep X Y} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} (h : s.IsRealizedBy F G E) :
    (step s).IsRealizedBy G F E.reverse := by
  rw [step_eq_reverse]
  exact h.reverse

/-! ### Movies -/

/-- The movie without steps is its own reverse. -/
theorem movie_nil (X : Σ P : Diagram.PD, P.Orientation) : movie (Movie.nil X) = Movie.nil X :=
  rfl

/-- The last step comes first. -/
theorem movie_snoc (m : Movie X Y) (s : MovieStep Y Z) :
    movie (m.snoc s) =
      @Quiver.Path.comp _ movieQuiver _ _ _ ((Movie.nil Z).snoc (step s)) (movie m) :=
  rfl

/-- The reverse of a movie in the library is the movie read backwards. -/
theorem movie_eq_reverse (m : Movie X Y) : movie m = m.reverse := by
  induction m with
  | nil => rw [Movie.reverse_nil]; rfl
  | cons m s ih => rw [Movie.reverse_snoc, ← ih, ← step_eq_reverse]; rfl

/-- If a movie presents a link cobordism, then the movie read backwards presents the cobordism
turned upside down. -/
theorem represents_movie {m : Movie X Z} {F₀ : Frame X}
    {J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    {S : LinkCobordism F₀.link F₁.link} (hm : m.Represents F₀ J F₁ S) :
    (movie m).Represents F₁ J.reverse F₀ S.reverse := by
  rw [movie_eq_reverse]
  exact hm.reverse

/-- A movie read backwards twice is the movie. -/
theorem movie_movie (m : Movie X Y) : movie (movie m) = m :=
  @Quiver.Path.reverse_reverse _ movieQuiver (@Quiver.HasInvolutiveReverse.mk _ movieQuiver
    (@Quiver.HasReverse.mk _ movieQuiver step) step_step) X Y m

/-- A birth followed by a saddle is read backwards as a saddle followed by a death. -/
theorem kinds_movie_birth_saddle (s : MovieStep X Y) (s' : MovieStep Y Z) (hs : s.kind = .birth)
    (hs' : s'.kind = .saddle) :
    (movie (((Movie.nil X).snoc s).snoc s')).kinds = [.saddle, .death] := by
  show (((Movie.nil Z).snoc (step s')).snoc (step s)).kinds = _
  rw [(Movie.kinds_snoc _ _).2, Movie.kinds_single, (kind_step s).1 hs, (kind_step s').2.2.1 hs']
  rfl

/-! ### An example -/

/-- The movie in which a circle is born presents a disc from the empty link to the unknot.  Read
backwards it presents the disc turned upside down, and the circle dies. -/
theorem exists_represents_disc (o₀ : (Diagram.Example.unlink 0).Orientation)
    (o₁ : (Diagram.Example.unlink 1).Orientation) :
    ∃ (F₀ : Frame ⟨Diagram.Example.unlink 0, o₀⟩) (F₁ : Frame ⟨Diagram.Example.unlink 1, o₁⟩)
      (E : LinkCobordism F₀.link F₁.link)
      (m : Movie ⟨Diagram.Example.unlink 0, o₀⟩ ⟨Diagram.Example.unlink 1, o₁⟩),
      m.kinds = [.birth] ∧ m.Represents F₀ [] F₁ E ∧ (movie m).kinds = [.death] ∧
        (movie m).Represents F₁ [] F₀ E.reverse := by
  obtain ⟨F₀, F₁, E, -, b, -, -, -, hb, -, hbE, -⟩ := exists_isRealizedBy_birth_death o₀ o₁
  have h := Movie.represents_single_of_isShownBy hbE.isShownBy
  refine ⟨F₀, F₁, E, (Movie.nil _).snoc b, by rw [Movie.kinds_single, hb], h, ?_,
    represents_movie h⟩
  show ((Movie.nil _).snoc (step b)).kinds = _
  rw [Movie.kinds_single, (kind_step b).1 hb]

end Published2.ReversedMovie.Sanity
