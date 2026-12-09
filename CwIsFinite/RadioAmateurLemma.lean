-- Radio amateur lemma: a digital mode QSO can be parsed with a finite state automaton
--
import CwIsFinite.DFA
import CwIsFinite.MorseSymbol

/-- The radio amateur lemma states that a digital mode QSO can be parsed with a finite state automaton. --/
def radioAmateurLemma (dfa : DFA MorseSymbol) (qso : List (List MorseSymbol)) : Prop :=
  ∀ qso' : List MorseSymbol, qso' ∈ qso → ∀ state : dfa.State,
  ∀ symbol : MorseSymbol, symbol ∈ qso' → dfa.transition state symbol ∈ dfa.states

/-- The radio amateur lemma holds for a finite state automaton and a list of Morse symbols. --/
theorem radioAmateurLemma_holds (dfa : DFA MorseSymbol) (qso : List (List MorseSymbol)) :
  radioAmateurLemma dfa qso :=
  by
    intro qso'
    intro qso'_in_qso
    intro state
    intro symbol
    intro symbol_in_qso'
    exact dfa.transition state symbol
    exact dfa.states_complete (dfa.transition state symbol)
    exact dfa.accepting (dfa.transition state symbol)
