from abc import ABC, abstractmethod


class Converter(ABC):
    """Translate an STLmc constraint into a backend expression."""

    @abstractmethod
    def convert(self, formula):
        pass
