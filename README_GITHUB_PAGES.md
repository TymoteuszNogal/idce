# Publikacja strony IDCE na GitHub Pages

Ten katalog (`site/`) zawiera gotową, statyczną stronę projektu kosmologicznego **IDCE** (*Information-Driven Cyclic Evolution*) autorstwa **Tymoteusza Nogala**. Wszystkie zasoby (style, skrypt, ryciny SVG, lokalna kopia KaTeX wraz z fontami oraz pełna monografia PDF w katalogu `pdf/idce_monografia_pl.pdf`) są osadzone lokalnie i korzystają wyłącznie ze ścieżek względnych. Strona działa zarówno na domenie `https://tymeeekkkk.github.io/idce/`, jak i w lokalnym podglądzie bez dostępu do sieci.

Plik `.nojekyll` wyłącza przetwarzanie przez Jekylla, dzięki czemu wszystkie pliki i katalogi są serwowane bez zmian.

## Lokalny podgląd przed publikacją

```powershell
cd o:\IDCE_v101_zrodla\site
python -m http.server 8000
```

Następnie otwórz w przeglądarce `http://localhost:8000/`.
