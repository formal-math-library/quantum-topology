/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.BarNatan.MovieMap.Statements
import Canon.BarNatan.MovieMap.Proofs.Theorem

example : type_of% @BarNatan.movie_map_eq_of_represents := @BarNatan.movie_map_eq_of_represents_proved
#print axioms BarNatan.movie_map_eq_of_represents_proved
